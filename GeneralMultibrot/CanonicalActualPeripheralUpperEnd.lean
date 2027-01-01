/-
Private general-degree Multibrot. True covering-induced universal
strip equivalence preserves the opposite ideal axis as well as the
marked lower end. The upper-end limit follows from compactness in
one actual e-deck fundamental interval and inverse low coverage.
This permits lifting actual proper paths between BOTH ideal ends.
-/
module
public import GeneralMultibrot.CanonicalActualPeripheralFiberCount

@[expose] public section
open Set Filter Topology Metric Function Complex
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.PrimitiveExteriorAccess.ExteriorStrip (shifted_fundamental)
set_option maxHeartbeats 1800000

/-- Exact integral reverse deck of the actual covering lift. -/
theorem actual_peripheral_reverse_int_deck {k : ℝ} {R : ℂ→ℂ} {e : ℤ}
    (Rper : ∀ z∈S k,R (z+e)=R z+1) :
    ∀ z∈S k,∀ n:ℤ,R (z+(n:ℂ)*e)=R z+n := by
  intro z hz n
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hzn : z+(n:ℂ)*e∈S k := by simpa [S] using hz
    have hp := Rper _ hzn
    push_cast at hp ih ⊢
    rw [show z+((n:ℂ)+1)*e=z+(n:ℂ)*e+e by ring,hp,ih]
    ring
  | pred n ih =>
    have hzn : z+(-n-1:ℤ)*(e:ℂ)∈S k := by simpa [S] using hz
    have hp := Rper _ hzn
    push_cast at hp ih ⊢
    rw [show z+(-(n:ℂ)-1)*e+e=z+(-(n:ℂ))*e by ring,ih] at hp
    linear_combination -hp

/-- The genuine upper-end map is uniform without a physical boundary
extension: the inverse image of a compact fundamental middle
rectangle is bounded strictly below the upper ideal axis. -/
theorem actual_peripheral_upper_uniform {h k : ℝ} (hh : 0<h) {T R : ℂ→ℂ}
    {e : ℤ} (he : 0<e) (Rd : DifferentiableOn ℂ R (S k))
    (Tm : MapsTo T (S h) (S k)) (Rm : MapsTo R (S k) (S h))
    (hRT : ∀ z∈S h,R (T z)=z) (hTR : ∀ z∈S k,T (R z)=z)
    (Tp : ∀ z∈S h,T (z+1)=T z+e)
    (Rlow : ∀ ε>0,∃ δ>0,∀ z∈S k,z.im<δ→(R z).im<ε) :
    ∀ η>0,∃ δ>0,∀ z∈S h,h-δ<z.im→k-η<(T z).im := by
  intro η hη
  by_cases hkη : k≤η
  · exact ⟨h,hh,fun z hz _=>by linarith [(Tm hz).1]⟩
  have hkη' : 0<k-η := sub_pos.mpr (lt_of_not_ge hkη)
  have her : (0:ℝ)<e := by exact_mod_cast he
  obtain ⟨r₀,hr₀,hRlow⟩ := Rlow (h/2) (half_pos hh)
  let r := min r₀ (k-η)/2
  have hr : 0<r := half_pos (lt_min hr₀ hkη')
  have hrr : r<r₀ := (half_lt_self (lt_min hr₀ hkη')).trans_le (min_le_left _ _)
  have hrk : r<k-η := (half_lt_self (lt_min hr₀ hkη')).trans_le (min_le_right _ _)
  let C : Set ℂ := Icc (0:ℝ) (e:ℝ) ×ℂ Icc r (k-η)
  have hCc : IsCompact C := isCompact_Icc.reProdIm isCompact_Icc
  have hCn : C.Nonempty := ⟨(r:ℂ)*I,mem_reProdIm.mpr ⟨by simpa using her.le,
    by simpa using hrk.le⟩⟩
  have hCk : C⊆S k := fun w hw=>⟨hr.trans_le (mem_reProdIm.mp hw).2.1,
    (mem_reProdIm.mp hw).2.2.trans_lt (by linarith)⟩
  obtain ⟨m,hm,hMax⟩ := hCc.exists_isMaxOn hCn
    (continuous_im.comp_continuousOn (Rd.continuousOn.mono hCk))
  have hmh : (R m).im<h := (Rm (hCk hm)).2
  let δ := min (h/2) (h-(R m).im)
  have hδ : 0<δ := lt_min (half_pos hh) (sub_pos.mpr hmh)
  have hδh : δ≤h/2 := min_le_left _ _
  have hδm : δ≤h-(R m).im := min_le_right _ _
  have hRper := actual_peripheral_reverse_deck Tm Rm hRT hTR Tp
  have hRint := actual_peripheral_reverse_int_deck hRper
  refine ⟨δ,hδ,?_⟩
  intro z hz hzUpper
  by_contra! hzT
  have hzTr : r≤(T z).im := by
    by_contra! he
    have h := hRlow _ (Tm hz) (he.trans hrr)
    rw [hRT _ hz] at h
    linarith
  obtain ⟨n,hn,hn'⟩ := shifted_fundamental 0 ((T z).re/e)
  let w := T z-(n:ℂ)*e
  have hwk : w∈S k := by simpa [w,S] using Tm hz
  have hwi : w.im=(T z).im := by simp [w]
  have hwr : w.re=(T z).re-(n:ℝ)*(e:ℝ) := by simp [w,mul_re]
  have hw0 : 0≤w.re := by
    rw [hwr]
    have h := (le_div_iff₀ her).mp (by simpa using hn : (n:ℝ)≤(T z).re/e)
    linarith
  have hwe : w.re≤(e:ℝ) := by
    push_cast at hn'
    have h := (div_lt_iff₀ her).mp (by simpa using hn' : (T z).re/e<(n:ℝ)+1)
    rw [hwr]
    linarith
  have hwC : w∈C := mem_reProdIm.mpr ⟨⟨hw0,hwe⟩,by rw [hwi];exact ⟨hzTr,hzT⟩⟩
  have h := hRint w hwk n
  rw [show w+(n:ℂ)*e=T z by dsimp [w];ring,hRT _ hz] at h
  have hIm := congrArg Complex.im h
  simp only [add_im,Complex.intCast_im,add_zero] at hIm
  have hB := hMax hwC
  change (R w).im≤(R m).im at hB
  linarith

/-- Genuine upper ordinary inverse limit from the actual reflected
lower theorem applied to the rotated upper ends. -/
theorem actual_peripheral_upper_inverse_limits {h k : ℝ} (hh : 0<h)
    {T R : ℂ→ℂ} {e : ℤ} (he : 0<e)
    (Td : DifferentiableOn ℂ T (S h)) (Rd : DifferentiableOn ℂ R (S k))
    (Tm : MapsTo T (S h) (S k)) (Rm : MapsTo R (S k) (S h))
    (hRT : ∀ z∈S h,R (T z)=z) (hTR : ∀ z∈S k,T (R z)=z)
    (Tp : ∀ z∈S h,T (z+1)=T z+e)
    (Rlow : ∀ ε>0,∃ δ>0,∀ z∈S k,z.im<δ→(R z).im<ε) :
    ∀ y : ℝ,∃ x : ℝ,Tendsto R (𝓝[S k] ((y:ℂ)+k*I)) (𝓝 ((x:ℂ)+h*I)) := by
  let T' : ℂ→ℂ := fun z=>k*I-T (h*I-z)
  let R' : ℂ→ℂ := fun z=>h*I-R (k*I-z)
  have hS (a : ℝ) : MapsTo (fun z : ℂ=>a*I-z) (S a) (S a) := by
    intro z hz
    change 0<(a*I-z).im∧(a*I-z).im<a
    simp
    exact ⟨hz.2,hz.1⟩
  have Td' : DifferentiableOn ℂ T' (S h) := ((Td.comp (by fun_prop) (hS h)).const_sub _)
  have Tm' : MapsTo T' (S h) (S k) := (hS k).comp (Tm.comp (hS h))
  have hRT' : ∀ z∈S h,R' (T' z)=z := by
    intro z hz
    dsimp [R',T']
    rw [sub_sub_cancel,hRT _ (hS h hz)]
    ring
  have Ti' : InjOn T' (S h) := fun z hz w hw heq=>by rw [←hRT' z hz,←hRT' w hw,heq]
  have Tp' : ∀ z∈S h,T' (z+1)=T' z+e := by
    intro z hz
    have hShift := actual_peripheral_lift_int_shift Tp (h*I-z) (hS h hz) (-1:ℤ)
    push_cast at hShift
    dsimp [T']
    rw [show (h:ℂ)*I-(z+1)=(h:ℂ)*I-z+(-1:ℂ) by ring,hShift]
    ring
  have Tlow' : ∀ ε>0,∃ δ>0,∀ z∈S h,z.im<δ→(T' z).im<ε := by
    intro ε hε
    obtain ⟨δ,hδ,hUp⟩ := actual_peripheral_upper_uniform hh he Rd Tm Rm hRT hTR Tp Rlow ε hε
    refine ⟨δ,hδ,?_⟩
    intro z hz hzi
    have h := hUp _ (hS h hz) (by simp;linarith)
    dsimp [T']
    simp
    linarith
  obtain ⟨G,b,Gc,Gd,Gi,GE,Gneg,bc,bm,bp,Gax,hlim⟩ :=
    actual_reflected_peripheral_boundary hh he Td' Tm' Ti' Tp' Tlow'
  have hbs := actual_periodic_real_cover_surjective he bc bp
  intro y
  obtain ⟨x,hx⟩ := hbs (-y)
  have hInv := actual_reflected_cover_inverse_mark (k:=k) hh hRT' Gd Gi GE Gneg Gax x
  rw [hx] at hInv
  have hInv' : Tendsto R' (𝓝[S k] (-(y:ℂ))) (𝓝 (x:ℂ)) := by
    simpa only [ofReal_neg] using hInv
  let F : ℂ→ℂ := fun w=>k*I-w
  have hf : Tendsto F (𝓝[S k] ((y:ℂ)+k*I)) (𝓝[S k] (-y:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono fun z hz=>hS k hz⟩
    have hfc : Continuous F := by dsimp [F];fun_prop
    have h := hfc.continuousAt (x:=((y:ℂ)+k*I)) |>.tendsto
    have hEq : F ((y:ℂ)+k*I)=(-y:ℂ) := by dsimp [F];ring
    rw [hEq] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hLimit := (hInv'.comp hf).const_sub ((h:ℂ)*I)
  refine ⟨-x,?_⟩
  have hFun : (fun z : ℂ=>h*I-R' (F z))=R := by funext z;dsimp [R',F];rw [sub_sub_cancel,sub_sub_cancel]
  change Tendsto (fun z:ℂ=>h*I-R' (F z)) _ _ at hLimit
  rw [hFun] at hLimit
  have hValue : h*I-(x:ℂ)=(-x:ℂ)+h*I := by ring
  rw [hValue] at hLimit
  simpa only [ofReal_neg] using hLimit

end GeneralMultibrot.CanonicalFullContinuum
