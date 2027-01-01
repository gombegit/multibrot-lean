/- Actual normalized Abel chart for strict preperiodic parameter-ray exclusion. -/
module

public import GeneralMultibrot.ActualFirstReturnLifting
public import GeneralMultibrot.TauCeti.Analysis.Convex.SimplyConnected

noncomputable section
@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.ParabolicCriticalBasin
open GeneralMultibrot.ParabolicBasinAbel GeneralMultibrot.ParabolicFirstReturnAbel
open GeneralMultibrot.ParabolicBasinPeriod GeneralMultibrot.ActualFirstReturnLifting

namespace GeneralMultibrot.CanonicalParabolicInverse
set_option maxHeartbeats 1000000

theorem actual_minimal_basin_abel_with_chart {d N p : ℕ} (hd : 2≤d)
    {c b : ℂ} (hN : 0<N) (hp : 0<p) (hpN : p∣N)
    (hc : c∈interior (filledJuliaSet d c))
    (hPN : (criticalIter d c)^[p] '' fatouComponent d c c=fatouComponent d c c)
    (hfix : (criticalIter d c)^[N] b=b) (hμ : cycleMultiplier d c b N=1)
    (hconv : ∀ z∈fatouComponent d c c,Tendsto
      (fun j : ℕ=>((criticalIter d c)^[N])^[j] z) atTop (𝓝 b)) :
    let U := fatouComponent d c c
    let F := (criticalIter d c)^[N]
    let P := (criticalIter d c)^[p]
    ∃ (m : ℕ) (V : Set ℂ) (Ψ : ℂ→ℂ),0<m ∧ N=p*m ∧ IsOpen V ∧ V⊆U ∧
      DifferentiableOn ℂ Ψ U ∧ InjOn Ψ V ∧ Ψ c=0 ∧ MapsTo F V V ∧
      (∀ z∈U,Ψ (P z)=Ψ z+1) ∧
      (∀ z∈U,∃ j : ℕ,F^[j] z∈V) ∧
      (∀ z∈U,∀ w∈U,Ψ z=Ψ w ↔ ∃ j : ℕ,F^[j] z=F^[j] w) ∧
      (∀ M>0,∀ᶠ j : ℕ in atTop,ball ((m:ℂ)*(j:ℂ)) M⊆Ψ '' V) := by
  intro U F P
  obtain ⟨m,hm⟩ := hpN
  have hm0 : 0<m := by by_contra! hn; rw [Nat.eq_zero_of_le_zero hn,mul_zero] at hm; omega
  have hEq : F=P^[m] := by dsimp [F,P]; rw [hm,Function.iterate_mul]
  have hPP : P '' U=U := hPN
  have hAux (j : ℕ) : P^[j] '' U=U := by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ',image_comp,ih,hPP]
  have hFF : F '' U=U := hEq.symm ▸ hAux m
  obtain ⟨V,Φ,hVo,hΦ,hFV,hΦinj,hShift,hEntry,hFib,hVU,hDisks⟩ :=
    actual_global_abel_with_absorbing_chart hd hN hfix hμ hc hFF hconv
  have hPm : MapsTo P U U := fun z hz=>by
    have hh : P z∈P '' U := ⟨z,hz,rfl⟩
    rwa [hPP] at hh
  have hΦV : InjOn Φ V := by
    intro x hx y hy he
    exact hΦinj (show x∈V∩U from ⟨hx,hVU hx⟩) (show y∈V∩U from ⟨hy,hVU hy⟩) he
  have hU_ne : U.Nonempty := ⟨c,mem_connectedComponentIn hc⟩
  have hFraction := first_return_fractional_translation hVo hVU hU_ne
    hm0 hEq ((differentiable_criticalIter d c).iterate p).differentiableOn hPm hΦ hΦV hFV hShift hEntry hDisks
  let Ψ := fun z=> (m:ℂ)*(Φ z-Φ c)
  have hmC : (m:ℂ)≠0 := by exact_mod_cast hm0.ne'
  have hmR : (0:ℝ)<(m:ℝ) := by exact_mod_cast hm0
  have hcU : c∈U := mem_connectedComponentIn hc
  have hFU : MapsTo F U U := hEq.symm ▸ hPm.iterate m
  have hFShift (j : ℕ) : Φ (F^[j] c)=Φ c+(j:ℂ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply',hShift _ (hFU.iterate _ hcU),ih]
      push_cast; ring
  refine ⟨m,V,Ψ,hm0,hm,hVo,hVU,(hΦ.sub_const _).const_mul _,?_,?_,hFV,?_,hEntry,?_,?_⟩
  · intro z hz w hw he
    have hEq : Φ z-Φ c=Φ w-Φ c := mul_left_cancel₀ hmC he
    exact hΦV hz hw (by linear_combination hEq)
  · simp [Ψ]
  · intro z hz
    dsimp [Ψ]
    rw [hFraction z hz]
    field_simp
    ring
  · intro z hz w hw
    change (m:ℂ)*(Φ z-Φ c)=(m:ℂ)*(Φ w-Φ c) ↔ _
    exact ⟨fun h=>(hFib z hz w hw).mp (by
      have he : Φ z-Φ c=Φ w-Φ c := mul_left_cancel₀ hmC h
      linear_combination he),fun h=>by rw [(hFib z hz w hw).mpr h]⟩
  · intro M hM
    filter_upwards [hDisks c hcU (M/(m:ℝ)) (div_pos hM hmR)] with j hj
    intro w hw
    rw [mem_ball_iff_norm] at hw
    let t := w/(m:ℂ)+Φ c
    have ht : t∈ball (Φ (F^[j] c)) (M/(m:ℝ)) := by
      rw [hFShift,mem_ball_iff_norm]
      have he : t-(Φ c+(j:ℂ))=(w-(m:ℂ)*(j:ℂ))/(m:ℂ) := by
        dsimp [t]; field_simp; ring
      rw [he,norm_div,Complex.norm_natCast]
      exact div_lt_div_of_pos_right hw hmR
    obtain ⟨v,hv,hve⟩ := hj ht
    refine ⟨v,hv,?_⟩
    change (m:ℂ)*(Φ v-Φ c)=w
    rw [hve]
    dsimp [t]; field_simp; ring

/-- Half-infinite horizontal strip. -/
def halfStrip (R H : ℝ) : Set ℂ := {w| R<w.re ∧ |w.im|<H}

theorem halfStrip_open (R H : ℝ) : IsOpen (halfStrip R H) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_im.abs continuous_const)

theorem halfStrip_convex (R H : ℝ) : Convex ℝ (halfStrip R H) := by
  have he : halfStrip R H=Complex.reLm ⁻¹' Ioi R ∩ Complex.imLm ⁻¹' Ioo (-H) H := by
    ext w; simp [halfStrip,abs_lt]
  rw [he]
  exact ((convex_Ioi R).linear_preimage Complex.reLm).inter
    ((convex_Ioo (-H) H).linear_preimage Complex.imLm)

theorem halfStrip_real (R H x : ℝ) (hx : R<x) (hH : 0<H) :
    (x:ℂ)∈halfStrip R H := by simpa [halfStrip] using ⟨hx,hH⟩

theorem halfStrip_ne (R H : ℝ) (hH : 0<H) : (halfStrip R H).Nonempty :=
  ⟨((R+1:ℝ):ℂ),halfStrip_real R H _ (by linarith) hH⟩

theorem halfStrip_mono {R R' H H' : ℝ} (hR : R≤R') (hH : H'≤H) :
    halfStrip R' H'⊆halfStrip R H := fun w hw=>⟨hR.trans_lt hw.1,hw.2.trans_le hH⟩

theorem halfStrip_add_one {R H : ℝ} {w : ℂ} (hw : w∈halfStrip (R-1) H) :
    w+1∈halfStrip R H := by
  obtain ⟨ha,hb⟩ := hw
  change R < (w+1).re ∧ |(w+1).im|<H
  simp only [Complex.add_re,Complex.one_re,Complex.add_im,Complex.one_im,add_zero]
  exact ⟨by linarith,hb⟩

/-- Full high half-strips are contained in the genuine absorbing
Abel image. No assumed Fatou-coordinate surjectivity. -/
theorem high_halfStrip_subset_image {m : ℕ} (hm : 0<m)
    {V : Set ℂ} {Ψ : ℂ→ℂ}
    (hDisks : ∀ M>0,∀ᶠ j : ℕ in atTop,ball ((m:ℂ)*(j:ℂ)) M⊆Ψ '' V)
    {H : ℝ} (hH : 0<H) :
    ∃ N : ℕ,0<N ∧ halfStrip ((N:ℝ)-1/2) H⊆Ψ '' V := by
  have hmR : (0:ℝ)<(m:ℝ) := by exact_mod_cast hm
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (hDisks (H+(m:ℝ)+1) (by linarith))
  let N := m*(J+1)
  have hN : 0<N := by dsimp [N]; positivity
  refine ⟨N,hN,?_⟩
  intro w hw
  have hwr : ((N:ℝ)-1/2)<w.re := hw.1
  have hwi : |w.im|<H := hw.2
  have hm1 : (1:ℝ)≤(m:ℝ) := by exact_mod_cast (show 1≤m by omega)
  have hNexp : (N:ℝ)=(m:ℝ)*((J:ℝ)+1) := by dsimp [N]; push_cast; ring
  have hwJ : (J:ℝ)≤w.re/(m:ℝ) := by
    rw [le_div_iff₀ hmR]
    nlinarith
  have hwr0 : 0≤w.re/(m:ℝ) := (Nat.cast_nonneg J).trans hwJ
  let j := ⌊w.re/(m:ℝ)⌋₊
  have hjJ : J≤j := Nat.le_floor hwJ
  have hjlo : (j:ℝ)≤w.re/(m:ℝ) := Nat.floor_le hwr0
  have hjhi : w.re/(m:ℝ)<(j:ℝ)+1 := Nat.lt_floor_add_one _
  have hlo := (le_div_iff₀ hmR).1 hjlo
  have hhi := (div_lt_iff₀ hmR).1 hjhi
  have hmem : w∈ball ((m:ℂ)*(j:ℂ)) (H+(m:ℝ)+1) := by
    rw [mem_ball_iff_norm]
    apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
    simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.natCast_re,Complex.natCast_im,mul_zero,zero_mul,sub_zero,add_zero]
    rw [abs_of_nonneg (by nlinarith : 0≤w.re-(m:ℝ)*(j:ℝ))]
    nlinarith
  exact hJ j hjJ hmem

/-- A genuine analytic inverse branch on a normalized strip. -/
structure InverseStrip (P Ψ : ℂ→ℂ) (U : Set ℂ) (R H : ℝ) (J : ℂ→ℂ) : Prop where
  holo : DifferentiableOn ℂ J (halfStrip R H)
  maps : MapsTo J (halfStrip R H) U
  right_inv : ∀ w∈halfStrip R H,Ψ (J w)=w
  shift : ∀ w∈halfStrip R H,J (w+1)=P (J w)

theorem InverseStrip.restrict {P Ψ : ℂ→ℂ} {U : Set ℂ} {R R' H H' : ℝ}
    {J : ℂ→ℂ} (h : InverseStrip P Ψ U R H J) (hR : R≤R') (hH : H'≤H) :
    InverseStrip P Ψ U R' H' J :=
  ⟨h.holo.mono (halfStrip_mono hR hH),h.maps.mono_left (halfStrip_mono hR hH),
    fun w hw=>h.right_inv w (halfStrip_mono hR hH hw),
    fun w hw=>h.shift w (halfStrip_mono hR hH hw)⟩

/-- Initial high inverse from the actual absorbing chart, with
exact shift for the minimal return (rather than only its iterate). -/
theorem initial_inverseStrip {U V : Set ℂ} {P Ψ : ℂ→ℂ} {m : ℕ} {c : ℂ}
    (hm : 0<m) (hcU : c∈U) (hVo : IsOpen V) (hVU : V⊆U)
    (hΨ : DifferentiableOn ℂ Ψ U) (hInj : InjOn Ψ V) (hZero : Ψ c=0)
    (hP : Differentiable ℂ P) (hPm : MapsTo P U U)
    (hF : MapsTo (P^[m]) V V)
    (hShift : ∀ z∈U,Ψ (P z)=Ψ z+1)
    (hEntry : ∀ z∈U,∃ j : ℕ,(P^[m])^[j] z∈V)
    (hDisks : ∀ M>0,∀ᶠ j : ℕ in atTop,ball ((m:ℂ)*(j:ℂ)) M⊆Ψ '' V)
    {H : ℝ} (hH : 0<H) :
    ∃ N : ℕ,0<N ∧ InverseStrip P Ψ U ((N:ℝ)-1/2) H (invFunOn Ψ V) := by
  obtain ⟨N,hN,hSub⟩ := high_halfStrip_subset_image hm hDisks hH
  let R := (N:ℝ)-1/2
  let D := halfStrip R H
  let J := invFunOn Ψ V
  have hDo := halfStrip_open R H
  have hJ : DifferentiableOn ℂ J D := (DifferentiableOn.invFunOn (hΨ.mono hVU) hVo hInj).mono hSub
  have hJV : MapsTo J D V := fun w hw=>by
    obtain ⟨z,hz,rfl⟩ := hSub hw
    exact invFunOn_apply_mem hz
  have hRight (w : ℂ) (hw : w∈D) : Ψ (J w)=w :=
    (show SurjOn Ψ V (Ψ '' V) from fun _ hy=>hy).rightInvOn_invFunOn (hSub hw)
  have hDShift : MapsTo (fun w : ℂ=>w+1) D D := by
    intro w hw
    exact halfStrip_add_one (halfStrip_mono (by linarith : R-1≤R) le_rfl hw)
  have hPShiftI (z : ℂ) (hz : z∈U) (i : ℕ) : Ψ (P^[i] z)=Ψ z+(i:ℂ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply',hShift _ (hPm.iterate _ hz),ih]
      push_cast; ring
  obtain ⟨a,ha⟩ := hEntry c hcU
  obtain ⟨b,hb⟩ := hEntry (P c) (hPm hcU)
  let j := max N (max a b)+1
  have hja : a≤j := by dsimp [j]; omega
  have hjb : b≤j := by dsimp [j]; omega
  have hjN : N≤j := by dsimp [j]; omega
  have hrc : (P^[m])^[j] c∈V := by
    rw [← Nat.sub_add_cancel hja, Function.iterate_add_apply]
    exact hF.iterate _ ha
  have hrPc : (P^[m])^[j] (P c)∈V := by
    rw [← Nat.sub_add_cancel hjb,Function.iterate_add_apply]
    exact hF.iterate _ hb
  have hPc : P ((P^[m])^[j] c)∈V := by
    simpa only [← Function.iterate_mul,← Function.iterate_succ_apply',Function.iterate_succ_apply] using hrPc
  let x : ℂ := ((m*j:ℕ):ℂ)
  have hx : x∈D := by
    have hmj : N≤m*j := hjN.trans (Nat.le_mul_of_pos_left j hm)
    have hh : (N:ℝ)≤((m*j:ℕ):ℝ) := by exact_mod_cast hmj
    change R<x.re ∧ |x.im|<H
    simp only [x,Complex.natCast_re,Complex.natCast_im,abs_zero]
    exact ⟨by dsimp [R]; linarith,hH⟩
  have hxj : Ψ ((P^[m])^[j] c)=x := by
    rw [← Function.iterate_mul,hPShiftI _ hcU,hZero,zero_add]
  have hJx : J x=(P^[m])^[j] c := hInj (hJV hx) hrc ((hRight _ hx).trans hxj.symm)
  have hPJx : P (J x)∈V := hJx.symm ▸ hPc
  have hEvt : (fun w : ℂ=>J (w+1)) =ᶠ[𝓝 x] (fun w=>P (J w)) := by
    have hPJ : ContinuousAt (fun w=>P (J w)) x := hP.continuous.continuousAt.comp
      (hJ.continuousOn.continuousAt (hDo.mem_nhds hx))
    filter_upwards [hDo.mem_nhds hx,hPJ (hVo.mem_nhds hPJx)] with w hw hpw
    apply hInj (hJV (hDShift hw)) hpw
    rw [hRight _ (hDShift hw),hShift _ (hVU (hJV hw)),hRight _ hw]
  have h₁ : DifferentiableOn ℂ (fun w : ℂ=>J (w+1)) D :=
    hJ.comp (by fun_prop) hDShift
  have h₂ : DifferentiableOn ℂ (fun w=>P (J w)) D :=
    hP.differentiableOn.comp hJ (mapsTo_univ _ _)
  exact ⟨N,hN,hJ,(fun _ hw=>hVU (hJV hw)),hRight,
    (h₁.analyticOnNhd hDo).eqOn_of_preconnected_of_eventuallyEq
      (h₂.analyticOnNhd hDo) (halfStrip_convex R H).isPreconnected hx hEvt⟩

/-- Extend a true return inverse strip leftward by one. The sole
obstruction is the critical value itself at coordinate zero. -/
theorem extend_inverseStrip_left {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈interior (filledJuliaSet d c)) (hp : 0<p)
    (hper : (criticalIter d c)^[p] '' fatouComponent d c c=fatouComponent d c c)
    (hmin : ∀ j : ℕ,0<j→j<p→
      (criticalIter d c)^[j] '' fatouComponent d c c≠fatouComponent d c c)
    {Ψ : ℂ→ℂ} (hZero : Ψ c=0)
    (hShift : ∀ z∈fatouComponent d c c,Ψ ((criticalIter d c)^[p] z)=Ψ z+1)
    {R H : ℝ} (hH : 0<H) {J : ℂ→ℂ}
    (hJ : InverseStrip ((criticalIter d c)^[p]) Ψ (fatouComponent d c c) R H J)
    (hAvoid : 0≤R ∨ J 0≠c) :
    ∃ J' : ℂ→ℂ,
      InverseStrip ((criticalIter d c)^[p]) Ψ (fatouComponent d c c) (R-1) H J' ∧
      EqOn J' J (halfStrip R H) := by
  let U := fatouComponent d c c
  let P := (criticalIter d c)^[p]
  let D := halfStrip R H
  let D' := halfStrip (R-1) H
  have hDo := halfStrip_open R H
  have hD'o := halfStrip_open (R-1) H
  have hD'c := (halfStrip_convex (R-1) H).isSimplyConnected (halfStrip_ne _ _ hH)
  have hSub : D⊆D' := halfStrip_mono (by linarith) le_rfl
  have hDShift : MapsTo (fun w : ℂ=>w+1) D' D := fun _=>halfStrip_add_one
  let F := fun w : ℂ=>J (w+1)
  have hF : DifferentiableOn ℂ F D' := hJ.holo.comp (by fun_prop) hDShift
  have hFm : MapsTo F D' U := hJ.maps.comp hDShift
  have hFa (w : ℂ) (hw : w∈D') : F w≠c := by
    intro he
    have hh := hJ.right_inv _ (hDShift hw)
    change Ψ (F w)=w+1 at hh
    rw [he,hZero] at hh
    rcases hAvoid with hR|hJ0
    · have h : R<(w+1).re := (hDShift hw).1
      rw [← hh,Complex.zero_re] at h
      linarith
    · apply hJ0
      change J (w+1)=c at he
      rwa [← hh] at he
  let w₀ : ℂ := ((R+1:ℝ):ℂ)
  have hw₀ : w₀∈D := halfStrip_real _ _ _ (by linarith) hH
  obtain ⟨J',hJ',hJ'm,hJ'0,hJ'e⟩ := lift_firstReturn_holomorphic hd hc hp hper hmin
    hD'o hD'c hF hFm hFa (hSub hw₀) (hJ.maps hw₀) (hJ.shift _ hw₀).symm
  have hEq : EqOn J' J D := firstReturn_lift_unique hd hc hp hper hmin
    (halfStrip_convex R H).isPreconnected (hJ'.continuousOn.mono hSub) hJ.holo.continuousOn
    (hJ'm.mono_left hSub) hJ.maps (fun w hw=>hJ'e w (hSub hw))
    (fun w hw=>(hJ.shift _ hw).symm) (fun w hw=>hFa w (hSub hw)) hw₀ hJ'0
  refine ⟨J',⟨hJ',hJ'm,?_,?_⟩,hEq⟩
  · intro w hw
    have he := hJ'e w hw
    have hh := hShift _ (hJ'm hw)
    rw [he,hJ.right_inv _ (hDShift hw)] at hh
    exact add_right_cancel hh.symm
  · intro w hw
    exact (hEq (hDShift hw)).trans (hJ'e w hw).symm

/-- Normalize the inverse on Re w> -1/2. For different strip
heights, branches still agree on their common high absorbing part. -/
theorem inverseStrip_to_zero {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈interior (filledJuliaSet d c)) (hp : 0<p)
    (hper : (criticalIter d c)^[p] '' fatouComponent d c c=fatouComponent d c c)
    (hmin : ∀ j : ℕ,0<j→j<p→
      (criticalIter d c)^[j] '' fatouComponent d c c≠fatouComponent d c c)
    {Ψ : ℂ→ℂ} (hZero : Ψ c=0)
    (hShift : ∀ z∈fatouComponent d c c,Ψ ((criticalIter d c)^[p] z)=Ψ z+1)
    {N : ℕ} {H : ℝ} (hH : 0<H) {J : ℂ→ℂ}
    (hJ : InverseStrip ((criticalIter d c)^[p]) Ψ (fatouComponent d c c) ((N:ℝ)-1/2) H J) :
    ∃ J' : ℂ→ℂ,InverseStrip ((criticalIter d c)^[p]) Ψ (fatouComponent d c c) (-1/2) H J' ∧
      EqOn J' J (halfStrip ((N:ℝ)-1/2) H) := by
  have aux (k : ℕ) (hk : k≤N) :
      ∃ J' : ℂ→ℂ,
        InverseStrip ((criticalIter d c)^[p]) Ψ (fatouComponent d c c)
          ((N:ℝ)-1/2-(k:ℝ)) H J' ∧
        EqOn J' J (halfStrip ((N:ℝ)-1/2) H) := by
    induction k with
    | zero => exact ⟨J,by simpa using hJ,fun _ _=>rfl⟩
    | succ k ih =>
      obtain ⟨A,hA,hEq⟩ := ih (by omega)
      have hk' : (k:ℝ)+1≤(N:ℝ) := by exact_mod_cast hk
      obtain ⟨B,hB,hBA⟩ := extend_inverseStrip_left hd hc hp hper hmin hZero hShift hH hA
        (Or.inl (by linarith))
      refine ⟨B,?_,fun w hw=>(hBA (halfStrip_mono (by linarith [Nat.cast_nonneg (α:=ℝ) k]) le_rfl hw)).trans (hEq hw)⟩
      rw [show (N:ℝ)-1/2-((k+1:ℕ):ℝ)=(N:ℝ)-1/2-(k:ℝ)-1 by push_cast; ring]
      exact hB
  obtain ⟨B,hB,hEq⟩ := aux N le_rfl
  refine ⟨B,?_,hEq⟩
  rw [show (-1/2:ℝ)=(N:ℝ)-1/2-(N:ℝ) by ring]
  exact hB

/-- Analytic uniqueness of two inverse strips from agreement with
the same fixed absorbing inverse at high real coordinate. -/
theorem inverseStrip_high_agree {P Ψ J K Q : ℂ→ℂ} {U : Set ℂ}
    {R S H L A B : ℝ} (hH : 0<H) (hL : 0<L)
    (hJ : InverseStrip P Ψ U R H J) (hK : InverseStrip P Ψ U S L K)
    (hJA : EqOn J Q (halfStrip A H)) (hKB : EqOn K Q (halfStrip B L)) :
    EqOn J K (halfStrip R H∩halfStrip S L) := by
  let D := halfStrip R H∩halfStrip S L
  let x : ℂ := ((max (max R S) (max A B)+1:ℝ):ℂ)
  have hxR : R<x.re := by dsimp [x]; linarith [le_max_left R S,le_max_left (max R S) (max A B)]
  have hxS : S<x.re := by dsimp [x]; linarith [le_max_right R S,le_max_left (max R S) (max A B)]
  have hxA : A<x.re := by dsimp [x]; linarith [le_max_left A B,le_max_right (max R S) (max A B)]
  have hxB : B<x.re := by dsimp [x]; linarith [le_max_right A B,le_max_right (max R S) (max A B)]
  have hxIm : x.im=0 := by simp [x]
  have hx : x∈D := ⟨⟨hxR,by rw [hxIm,abs_zero]; exact hH⟩,⟨hxS,by rw [hxIm,abs_zero]; exact hL⟩⟩
  have hxA' : x∈halfStrip A H := ⟨hxA,by rw [hxIm,abs_zero]; exact hH⟩
  have hxB' : x∈halfStrip B L := ⟨hxB,by rw [hxIm,abs_zero]; exact hL⟩
  have hEvt : J =ᶠ[𝓝 x] K := by
    filter_upwards [(halfStrip_open A H).mem_nhds hxA',(halfStrip_open B L).mem_nhds hxB'] with w hw hw'
    exact (hJA hw).trans (hKB hw').symm
  have hDo := (halfStrip_open R H).inter (halfStrip_open S L)
  exact ((hJ.holo.mono inter_subset_left).analyticOnNhd hDo).eqOn_of_preconnected_of_eventuallyEq
    ((hK.holo.mono inter_subset_right).analyticOnNhd hDo)
    ((halfStrip_convex R H).inter (halfStrip_convex S L)).isPreconnected hx hEvt

/-- Further left continuation is unrestricted if the inverse at
zero misses the actual critical value. -/
theorem inverseStrip_extend_arbitrary {d p : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈interior (filledJuliaSet d c)) (hp : 0<p)
    (hper : (criticalIter d c)^[p] '' fatouComponent d c c=fatouComponent d c c)
    (hmin : ∀ j : ℕ,0<j→j<p→
      (criticalIter d c)^[j] '' fatouComponent d c c≠fatouComponent d c c)
    {Ψ : ℂ→ℂ} (hZero : Ψ c=0)
    (hShift : ∀ z∈fatouComponent d c c,Ψ ((criticalIter d c)^[p] z)=Ψ z+1)
    {H : ℝ} (hH : 0<H) {J : ℂ→ℂ}
    (hJ : InverseStrip ((criticalIter d c)^[p]) Ψ (fatouComponent d c c) (-1/2) H J)
    (hJ0 : J 0≠c) (n : ℕ) :
    ∃ J' : ℂ→ℂ,InverseStrip ((criticalIter d c)^[p]) Ψ (fatouComponent d c c) (-1/2-(n:ℝ)) H J' ∧
      EqOn J' J (halfStrip (-1/2) H) := by
  induction n with
  | zero => exact ⟨J,by simpa using hJ,fun _ _=>rfl⟩
  | succ n ih =>
    obtain ⟨A,hA,hAJ⟩ := ih
    have hSub : halfStrip (-1/2) H⊆halfStrip (-1/2-(n:ℝ)) H :=
      halfStrip_mono (by linarith [Nat.cast_nonneg (α:=ℝ) n]) le_rfl
    have h0 : (0:ℂ)∈halfStrip (-1/2) H := by norm_num [halfStrip,hH]
    have hA0 : A 0≠c := (hAJ h0).symm ▸ hJ0
    obtain ⟨B,hB,hBA⟩ := extend_inverseStrip_left hd hc hp hper hmin hZero hShift hH hA (Or.inr hA0)
    refine ⟨B,?_,fun w hw=>(hBA (hSub hw)).trans (hAJ hw)⟩
    rw [show (-1/2:ℝ)-((n+1:ℕ):ℝ)=(-1/2:ℝ)-(n:ℝ)-1 by push_cast; ring]
    exact hB

/-- The actual inverse strip through the normalized critical value.
If the branch at zero were not the critical value, then unique
continuation would yield a globally bounded entire right inverse,
contrary to Liouville. -/
theorem canonical_parabolic_inverse_strip {d p m : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈interior (filledJuliaSet d c)) (hp : 0<p) (hm : 0<m)
    (hper : (criticalIter d c)^[p] '' fatouComponent d c c=fatouComponent d c c)
    (hmin : ∀ j : ℕ,0<j→j<p→
      (criticalIter d c)^[j] '' fatouComponent d c c≠fatouComponent d c c)
    {V : Set ℂ} {Ψ : ℂ→ℂ}
    (hVo : IsOpen V) (hVU : V⊆fatouComponent d c c)
    (hΨ : DifferentiableOn ℂ Ψ (fatouComponent d c c)) (hInj : InjOn Ψ V)
    (hZero : Ψ c=0)
    (hF : MapsTo (((criticalIter d c)^[p])^[m]) V V)
    (hShift : ∀ z∈fatouComponent d c c,Ψ ((criticalIter d c)^[p] z)=Ψ z+1)
    (hEntry : ∀ z∈fatouComponent d c c,∃ j : ℕ,(((criticalIter d c)^[p])^[m])^[j] z∈V)
    (hDisks : ∀ M>0,∀ᶠ j : ℕ in atTop,ball ((m:ℂ)*(j:ℂ)) M⊆Ψ '' V) :
    ∃ (J : ℂ→ℂ) (N : ℕ),
      InverseStrip ((criticalIter d c)^[p]) Ψ (fatouComponent d c c) (-1/2) 1 J ∧
      J 0=c ∧ EqOn J (invFunOn Ψ V) (halfStrip ((N:ℝ)-1/2) 1) ∧ 0<N := by
  classical
  let U := fatouComponent d c c
  let P := (criticalIter d c)^[p]
  have hcU : c∈U := mem_connectedComponentIn hc
  have hP : Differentiable ℂ P := (differentiable_criticalIter d c).iterate _
  have hPm : MapsTo P U U := fun z hz=>by
    have h : P z∈P '' U := ⟨z,hz,rfl⟩
    change P z∈P '' U at h
    rw [show P '' U=U from hper] at h
    exact h
  let H : ℕ→ℝ := fun n=>(n:ℝ)+1
  have hH (n : ℕ) : 0<H n := by dsimp [H]; positivity
  have hEx (n : ℕ) : ∃ (N : ℕ) (J : ℂ→ℂ),0<N ∧
      InverseStrip P Ψ U (-1/2) (H n) J ∧
      EqOn J (invFunOn Ψ V) (halfStrip ((N:ℝ)-1/2) (H n)) := by
    obtain ⟨N,hN,hInit⟩ := initial_inverseStrip hm hcU hVo hVU hΨ hInj hZero hP hPm hF hShift hEntry hDisks (hH n)
    obtain ⟨J,hJ,hEq⟩ := inverseStrip_to_zero hd hc hp hper hmin hZero hShift (hH n) hInit
    exact ⟨N,J,hN,hJ,hEq⟩
  choose N J hN hJ hJE using hEx
  have h00 (n : ℕ) : (0:ℂ)∈halfStrip (-1/2) (H n) := by
    norm_num [halfStrip,hH n]
  have hJ0n (n : ℕ) : J n 0=J 0 0 :=
    inverseStrip_high_agree (hH n) (hH 0) (hJ n) (hJ 0) (hJE n) (hJE 0) ⟨h00 n,h00 0⟩
  have hJ0 : J 0 0=c := by
    by_contra hne
    have hAx (n : ℕ) : ∃ A : ℂ→ℂ,
        InverseStrip P Ψ U (-1/2-(n:ℝ)) (H n) A ∧
        EqOn A (invFunOn Ψ V) (halfStrip ((N n:ℝ)-1/2) (H n)) := by
      obtain ⟨A,hA,hAJ⟩ := inverseStrip_extend_arbitrary hd hc hp hper hmin hZero hShift
        (hH n) (hJ n) ((fun he=>hne ((hJ0n n).symm.trans he))) n
      refine ⟨A,hA,fun w hw=>(hAJ (halfStrip_mono (by linarith [Nat.cast_nonneg (α:=ℝ) (N n)]) le_rfl hw)).trans (hJE n hw)⟩
    choose A hA hAE using hAx
    let D : ℕ→Set ℂ := fun n=>halfStrip (-1/2-(n:ℝ)) (H n)
    have hDo (n : ℕ) : IsOpen (D n) := halfStrip_open _ _
    have hAgree (n k : ℕ) : EqOn (A n) (A k) (D n∩D k) :=
      inverseStrip_high_agree (hH n) (hH k) (hA n) (hA k) (hAE n) (hAE k)
    have hCover (w : ℂ) : ∃ n : ℕ,w∈D n := by
      obtain ⟨n,hn⟩ := exists_nat_gt (|w.re|+|w.im|+1)
      refine ⟨n,?_⟩
      change -1/2-(n:ℝ)<w.re ∧ |w.im|<H n
      dsimp [H]
      constructor <;> linarith [neg_abs_le w.re,abs_nonneg w.re,abs_nonneg w.im]
    let G : ℂ→ℂ := fun w=>A (Nat.find (hCover w)) w
    have hG_eq (n : ℕ) : EqOn G (A n) (D n) :=
      fun w hw=>hAgree _ _ ⟨Nat.find_spec (hCover w),hw⟩
    have hG : Differentiable ℂ G := by
      intro w
      obtain ⟨n,hn⟩ := hCover w
      have hEv : ∀ᶠ z in 𝓝 w,z∈D n := (hDo n).mem_nhds hn
      have he : G =ᶠ[𝓝 w] A n := hEv.mono (hG_eq n)
      exact ((hA n).holo.differentiableAt ((hDo n).mem_nhds hn)).congr_of_eventuallyEq he
    have hGm (w : ℂ) : G w∈U :=
      (hA _).maps (Nat.find_spec (hCover w))
    have hGΨ (w : ℂ) : Ψ (G w)=w :=
      (hA _).right_inv w (Nat.find_spec (hCover w))
    have hK : range G⊆filledJuliaSet d c := by
      rintro _ ⟨w,rfl⟩
      exact interior_subset (connectedComponentIn_subset _ _ (hGm w))
    have hBound := (isCompact_filledJuliaSet hd c).isBounded.subset hK
    have heq := congrArg Ψ (hG.apply_eq_apply_of_bounded hBound 0 1)
    rw [hGΨ,hGΨ] at heq
    exact zero_ne_one heq
  refine ⟨J 0,N 0,?_,hJ0,?_,hN 0⟩
  · simpa [H] using hJ 0
  · simpa [H] using hJE 0

end GeneralMultibrot.CanonicalParabolicInverse
