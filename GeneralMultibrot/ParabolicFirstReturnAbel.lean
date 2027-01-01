/- Entire lift of a genuine periodic basin return in global Abel
coordinates. The m-th root of rigid translation is itself the
fractional translation. This avoids assuming a canonical local
Fatou coordinate adapted to the minimal return period. -/
module

public import GeneralMultibrot.EntireInjectiveAffine
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Biholomorph
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Inverse.Function

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function

namespace GeneralMultibrot.ParabolicFirstReturnAbel
set_option maxHeartbeats 1000000

/-- A commuting return of order m acts as translation by 1/m
in the actual Abel coordinate, provided the absorbing inverse
chart covers every fixed compact set after high translations.
The entire lift is constructed explicitly from the absorbing
inverse, and not postulated. -/
theorem first_return_fractional_translation {U V : Set ℂ}
    (hVo : IsOpen V) (hVU : V⊆U) (hne : U.Nonempty)
    {P F Φ : ℂ→ℂ} {m : ℕ} (hm : 0<m) (hF : F=P^[m])
    (hP : DifferentiableOn ℂ P U) (hPm : MapsTo P U U)
    (hΦ : DifferentiableOn ℂ Φ U) (hΦinj : InjOn Φ V)
    (hFV : MapsTo F V V)
    (hShift : ∀ z∈U,Φ (F z)=Φ z+1)
    (hEntry : ∀ z∈U,∃ n,F^[n] z∈V)
    (hDisks : ∀ z∈U,∀ M>0,∀ᶠ j : ℕ in atTop,ball (Φ (F^[j] z)) M⊆Φ '' V) :
    ∀ z∈U,Φ (P z)=Φ z+(m:ℂ)⁻¹ := by
  have hFU : MapsTo F U U := hF ▸ hPm.iterate m
  have hComm (i : ℕ) (z : ℂ) : P (F^[i] z)=F^[i] (P z) := by
    rw [hF,← Function.iterate_mul]
    exact (Function.iterate_succ_apply' P (m*i) z).symm.trans (Function.iterate_succ_apply P (m*i) z)
  have hShiftI (z : ℂ) (hz : z∈U) (i : ℕ) : Φ (F^[i] z)=Φ z+(i:ℂ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply',hShift _ (hFU.iterate _ hz),ih]
      push_cast; ring
  obtain ⟨z₀,hz₀⟩ := hne
  have hRepresent : ∀ w : ℂ,∃ n : ℕ,∃ z∈V,Φ z=w+(n:ℂ) := by
    intro w
    let M := ‖w-Φ z₀‖+1
    have hM : 0<M := by dsimp [M]; positivity
    obtain ⟨n,hn⟩ := (hDisks z₀ hz₀ M hM).exists
    have hmem : w+(n:ℂ)∈ball (Φ (F^[n] z₀)) M := by
      rw [hShiftI z₀ hz₀ n,mem_ball_iff_norm]
      have he : w+(n:ℂ)-(Φ z₀+(n:ℂ))=w-Φ z₀ := by ring
      rw [he]
      dsimp [M]; linarith
    obtain ⟨v,hv,he⟩ := hn hmem
    exact ⟨n,v,hv,he⟩
  choose! N Z hZ hZφ using hRepresent
  let K : ℂ→ℂ := fun w=>Φ (P (Z w))-(N w:ℂ)
  have hKformula (w : ℂ) (n : ℕ) (z : ℂ) (hz : z∈V) (he : Φ z=w+(n:ℂ)) :
      K w=Φ (P z)-(n:ℂ) := by
    let a := max (N w) n-N w
    let b := max (N w) n-n
    have ha : (a:ℂ)+(N w:ℂ)=(max (N w) n:ℕ) := by norm_cast; exact Nat.sub_add_cancel (le_max_left _ _)
    have hb : (b:ℂ)+(n:ℂ)=(max (N w) n:ℕ) := by norm_cast; exact Nat.sub_add_cancel (le_max_right _ _)
    have hEq : F^[a] (Z w)=F^[b] z := by
      apply hΦinj (hFV.iterate a (hZ w)) (hFV.iterate b hz)
      rw [hShiftI _ (hVU (hZ w)),hShiftI _ (hVU hz),hZφ,he]
      linear_combination ha-hb
    have he' := congrArg (fun v=>Φ (P v)) hEq
    rw [hComm,hComm,hShiftI _ (hPm (hVU (hZ w))),hShiftI _ (hPm (hVU hz))] at he'
    dsimp [K]
    linear_combination he' -ha+hb
  have hKformulaU (w : ℂ) (n : ℕ) (z : ℂ) (hz : z∈U) (he : Φ z=w+(n:ℂ)) :
      K w=Φ (P z)-(n:ℂ) := by
    obtain ⟨j,hj⟩ := hEntry z hz
    have he' : Φ (F^[j] z)=w+((n+j:ℕ):ℂ) := by rw [hShiftI _ hz,he]; push_cast; ring
    rw [hKformula w (n+j) (F^[j] z) hj he',hComm,hShiftI _ (hPm hz)]
    push_cast; ring
  have hKd : Differentiable ℂ K := by
    intro w
    let n := N w
    let W := Φ '' V
    let Q := invFunOn Φ V
    have hΦV := hΦ.mono hVU
    have hWo : IsOpen W := TauCeti.isOpen_image_of_differentiableOn_of_injOn hVo hΦV hΦinj
    have hQ : DifferentiableOn ℂ Q W := DifferentiableOn.invFunOn hΦV hVo hΦinj
    have hw : w+(n:ℂ)∈W := ⟨Z w,hZ w,hZφ w⟩
    have hQmap : MapsTo Q W V := by
      rintro w' ⟨v,hv,rfl⟩
      exact invFunOn_apply_mem hv
    have hQid : ∀ w'∈W,Φ (Q w')=w' := by
      rintro w' ⟨v,hv,rfl⟩
      exact invFunOn_apply_eq hv
    let W' := (fun v : ℂ=>v+(n:ℂ))⁻¹' W
    have hW'o : IsOpen W' := hWo.preimage (continuous_id.add continuous_const)
    have hw' : w∈W' := hw
    have hLocal : DifferentiableOn ℂ (fun v=>Φ (P (Q (v+(n:ℂ))))-(n:ℂ)) W' := by
      have hPQ := hP.comp hQ (hQmap.mono_right hVU)
      have hΦPQ := hΦ.comp hPQ (hPm.comp (hQmap.mono_right hVU))
      exact (hΦPQ.comp (differentiable_id.add_const _).differentiableOn (fun v hv=>hv)).sub_const _
    have hEq : K =ᶠ[𝓝 w] (fun v=>Φ (P (Q (v+(n:ℂ))))-(n:ℂ)) := by
      filter_upwards [hW'o.mem_nhds hw'] with v hv
      exact hKformula v n (Q (v+(n:ℂ))) (hQmap hv) (hQid _ hv)
    exact (hLocal.differentiableAt (hW'o.mem_nhds hw')).congr_of_eventuallyEq hEq
  have hPeriod (w : ℂ) : K (w+1)=K w+1 := by
    have he : Φ (F (Z w))=w+1+(N w:ℂ) := by rw [hShift _ (hVU (hZ w)),hZφ]; ring
    have heP : P (F (Z w))=F (P (Z w)) := by simpa only [Function.iterate_one] using hComm 1 (Z w)
    rw [hKformula (w+1) (N w) (F (Z w)) (hFV (hZ w)) he,heP]
    rw [hShift _ (hPm (hVU (hZ w)))]
    dsimp [K]; ring
  have hIter (w : ℂ) (i : ℕ) : K^[i] w=Φ (P^[i] (Z w))-(N w:ℂ) := by
    induction i with
    | zero => simp only [Function.iterate_zero,id_eq,hZφ,add_sub_cancel_right]
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih,
        hKformulaU _ (N w) (P^[i] (Z w)) (hPm.iterate i (hVU (hZ w))) (by ring),
        Function.iterate_succ_apply']
  have hRoot (w : ℂ) : K^[m] w=w+1 := by
    rw [hIter,← hF,hShift _ (hVU (hZ w)),hZφ]
    ring
  have hTranslation := EntireInjectiveAffine.entire_root_of_translation hKd hm hPeriod hRoot
  intro z hz
  have he := hKformulaU (Φ z) 0 z hz (by simp)
  rw [hTranslation,Nat.cast_zero,sub_zero] at he
  exact he.symm

end GeneralMultibrot.ParabolicFirstReturnAbel
