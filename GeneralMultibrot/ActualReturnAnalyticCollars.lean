/-
Genuine smooth Jordan collars for an arbitrary actual full-target
critical return. Riemann charts give analytic subdisk boundaries
inside the original domains (no boundary local connectivity needed).
The actual return has exact d-power parametrization between them.
-/
module
public import GeneralMultibrot.ActualReturnDiskNormalForm
public import GeneralMultibrot.ActualLittleFillCanonicalEquality
public import GeneralMultibrot.ProperExterior
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.BoundaryCorrespondence
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
public import GeneralMultibrot.TauCeti.Topology.JordanCurve.Basic
@[expose] public section
open Set Filter Topology Metric Complex Function TauCeti
open GeneralMultibrot
open GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.ActualLittleFillCanonicalEquality
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualReturnDegree
open GeneralMultibrot.ActualLittleConnected
namespace GeneralMultibrot.ActualReturnAnalyticCollars
set_option maxHeartbeats 2000000

/-- Every smaller conformal disk has a true analytic Jordan boundary
parametrized by the inverse Riemann chart, which is univalent on an
open neighborhood of its closure. -/
theorem actual_analytic_subdisk {U : Set ℂ} {z : ℂ}
    (C : DiskCoordinates U z) {r : ℝ} (hr : r∈Ioo 0 1) :
    let W := C.φ '' ball 0 r
    IsOpen W ∧ IsPreconnected W ∧ IsCompact (closure W) ∧
      closure W=C.φ '' closedBall 0 r ∧ closure W⊆U ∧
      frontier W=C.φ '' sphere 0 r ∧ IsJordanCurve (frontier W) ∧
      (∀ w∈closedBall 0 r,deriv C.φ w≠0) := by
  dsimp only
  let W := C.φ '' ball 0 r
  have hBsub : ball (0:ℂ) r⊆ball 0 1 := ball_subset_ball hr.2.le
  have hCbsub : closedBall (0:ℂ) r⊆ball 0 1 := closedBall_subset_ball hr.2
  have hfd := C.φd.mono hBsub
  have hfi := C.φb.injOn.mono hBsub
  have hWo : IsOpen W := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hfd hfi
  have hWc : IsPreconnected W := (convex_ball (0:ℂ) r).isPreconnected.image _ hfd.continuousOn
  have hCont : ContinuousOn C.φ (closure (ball 0 r)) := by
    rw [closure_ball _ hr.1.ne']
    exact C.φd.continuousOn.mono hCbsub
  have hCl := TauCeti.image_closure_eq_closure_image isBounded_ball hCont (fun _ _=>rfl)
  rw [closure_ball _ hr.1.ne'] at hCl
  have hWCl : closure W=C.φ '' closedBall 0 r := hCl.symm
  have hWComp : IsCompact (closure W) := hWCl.symm ▸
    (isCompact_closedBall _ _).image_of_continuousOn (C.φd.continuousOn.mono hCbsub)
  have hWU : closure W⊆U := hWCl.symm ▸ (image_subset_iff.mpr (fun _ hw=>C.φb.mapsTo (hCbsub hw)))
  have hFr := TauCeti.image_frontier_eq_frontier_image isOpen_ball isBounded_ball hfd hfi hCont (fun _ _=>rfl)
  rw [frontier_ball _ hr.1.ne'] at hFr
  have hJ : IsJordanCurve (frontier W) := hFr ▸
    (isJordanCurve_sphere (0:ℂ) hr.1).image
      (C.φd.continuousOn.mono (sphere_subset_closedBall.trans hCbsub))
      (C.φb.injOn.mono (sphere_subset_closedBall.trans hCbsub))
  exact ⟨hWo,hWc,hWComp,hWCl,hWU,hFr.symm,hJ,
    fun w hw=>ProperExterior.deriv_ne_zero_of_injOn isOpen_ball C.φd C.φb.injOn (hCbsub hw)⟩

/-- Analytic Jordan restrictions in the actual source and target,
preserving the exact little filled set. Their boundary power relation
and nonzero derivative data are explicit for subsequent QC gluing. -/
theorem actual_little_return_analytic_collars {d n : ℕ} (hd : 2≤d) (hn : 0<n)
    {c : ℂ} (L : LittleReturn d c n)
    (hU : L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0)
    (hVc : IsPreconnected L.V) (hVb : Bornology.IsBounded L.V)
    (hVf : IsPreconnected L.Vᶜ)
    (hSkip : ∀ z∈L.U,∀ i:ℕ,0 < i → i < n → (criticalIter d c)^[i] z≠0)
    (h0 : (0:ℂ)∈littleFill L) :
    ∃ L' : LittleReturn d c n,
      ∃ C₁ : DiskCoordinates L.U 0,
      ∃ C₂ : DiskCoordinates L.V ((criticalIter d c)^[n] 0),
      ∃ r∈Ioo (0:ℝ) 1,∃ ω : ℂ,‖ω‖=1 ∧
      L'.U=C₁.φ '' ball 0 r ∧ L'.V=C₂.φ '' ball 0 (r^d) ∧
      closure L'.U=C₁.φ '' closedBall 0 r ∧ closure L'.V=C₂.φ '' closedBall 0 (r^d) ∧
      closure L.U⊆L'.V ∧ closure L'.U⊆L.U ∧ closure L'.V⊆L.V ∧
      frontier L'.U=C₁.φ '' sphere 0 r ∧ frontier L'.V=C₂.φ '' sphere 0 (r^d) ∧
      IsJordanCurve (frontier L'.U) ∧ IsJordanCurve (frontier L'.V) ∧
      (∀ w∈closedBall 0 r,deriv C₁.φ w≠0) ∧
      (∀ w∈closedBall 0 (r^d),deriv C₂.φ w≠0) ∧
      (∀ w∈closedBall 0 r,(criticalIter d c)^[n] (C₁.φ w)=C₂.φ (ω*w^d)) ∧
      (criticalIter d c)^[n] '' frontier L'.U=frontier L'.V ∧
      (∀ z∈frontier L'.U,deriv ((criticalIter d c)^[n]) z≠0) ∧
      L'.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L'.V) 0 ∧
      littleFill L'=littleFill L := by
  let F := (criticalIter d c)^[n]
  obtain ⟨C₁,C₂,ω,hω,hPower⟩ := actual_little_return_disk_power hd hn L hU hVc hVb hVf hSkip h0
  have h0U : (0:ℂ)∈L.U := littleFill_subset_U L h0
  have h0cl := subset_closure h0U
  obtain ⟨x,hx,hmax⟩ := L.compactClosure.exists_isMaxOn ⟨0,h0cl⟩
    (C₂.ψd.continuousOn.norm.mono L.closureIn)
  have hx1 : ‖C₂.ψ x‖<1 := mem_ball_zero_iff.mp (C₂.ψb.mapsTo (L.closureIn hx))
  have hcont : Continuous (fun t : ℝ=>t^d) := by fun_prop
  have hNear : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ),‖C₂.ψ x‖<r^d :=
    (hcont.continuousAt.eventually (Ioi_mem_nhds (show ‖C₂.ψ x‖<(1:ℝ)^d by simpa using hx1))).filter_mono
      nhdsWithin_le_nhds
  have hrad : ∀ᶠ r : ℝ in 𝓝[<] (1:ℝ),r∈Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT one_pos
  obtain ⟨r,hr,hrPow⟩ := (hrad.and hNear).exists
  have hrD : r^d∈Ioo (0:ℝ) 1 := ⟨pow_pos hr.1 _,pow_lt_one₀ hr.1.le hr.2 (by omega : d≠0)⟩
  let U' := C₁.φ '' ball 0 r
  let V' := C₂.φ '' ball 0 (r^d)
  obtain ⟨hU'o,hU'c,hU'comp,hU'cl,hU'U,hU'fr,hU'J,hU'd⟩ := actual_analytic_subdisk C₁ hr
  obtain ⟨hV'o,hV'c,hV'comp,hV'cl,hV'V,hV'fr,hV'J,hV'd⟩ := actual_analytic_subdisk C₂ hrD
  have hVContains : closure L.U⊆V' := by
    intro z hz
    refine ⟨C₂.ψ z,?_,C₂.left z (L.closureIn hz)⟩
    rw [mem_ball_zero_iff]
    exact (show ‖C₂.ψ z‖≤‖C₂.ψ x‖ from hmax hz).trans_lt hrPow
  have hU'V' : closure U'⊆V' := hU'U.trans (subset_closure.trans hVContains)
  have hFullPow : ∀ w∈closedBall (0:ℂ) r,F (C₁.φ w)=C₂.φ (ω*w^d) := by
    intro w hw
    have hwD := closedBall_subset_ball hr.2 hw
    have hFV := L.maps (C₁.φb.mapsTo hwD)
    change (criticalIter d c)^[n] (C₁.φ w)=_
    rw [← C₂.left _ hFV,hPower w hwD]
  have hMap : MapsTo F U' V' := by
    rintro z ⟨w,hw,rfl⟩
    refine ⟨ω*w^d,?_,(hFullPow w (ball_subset_closedBall hw)).symm⟩
    rw [mem_ball_zero_iff,norm_mul,norm_pow,hω,one_mul]
    exact pow_lt_pow_left₀ (mem_ball_zero_iff.mp hw) (norm_nonneg _) (by omega : d≠0)
  have hBoundary : F '' frontier U'=frontier V' := by
    rw [hU'fr,hV'fr]
    ext y
    constructor
    · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩
      refine ⟨ω*w^d,?_,(hFullPow w (sphere_subset_closedBall hw)).symm⟩
      rw [mem_sphere_zero_iff_norm,norm_mul,hω,one_mul,norm_pow,mem_sphere_zero_iff_norm.mp hw]
    · rintro ⟨v,hv,rfl⟩
      have hω0 : ω≠0 := norm_ne_zero_iff.mp (by rw [hω]; exact one_ne_zero)
      obtain ⟨w,hwPow⟩ := IsAlgClosed.exists_pow_nat_eq (v/ω) (n:=d) (by omega)
      have hwN : ‖w‖^d=r^d := by
        rw [← norm_pow,hwPow,norm_div,hω,div_one,mem_sphere_zero_iff_norm.mp hv]
      have hwS : w∈sphere (0:ℂ) r := by
        rw [mem_sphere_zero_iff_norm]
        exact (pow_left_inj₀ (norm_nonneg _) hr.1.le (by omega : d≠0)).mp hwN
      refine ⟨C₁.φ w,⟨w,hwS,rfl⟩,?_⟩
      rw [hFullPow w (sphere_subset_closedBall hwS),hwPow,mul_comm,div_mul_cancel₀ _ hω0]
  have hbdDer : ∀ z∈frontier U',deriv F z≠0 := by
    intro z hz
    have hzU : z∈L.U := hU'U hz.1
    have hz0 : z≠0 := by
      intro he
      have h0U' : (0:ℂ)∈U' := ⟨0,mem_ball_self hr.1,C₁.φ0⟩
      exact hz.2 (hU'o.interior_eq.symm ▸ (he.symm ▸ h0U'))
    exact L.noncritical z hzU hz0
  have hUeq : U'=connectedComponentIn (F ⁻¹' V') 0 := by
    have h0U' : (0:ℂ)∈U' := ⟨0,mem_ball_self hr.1,C₁.φ0⟩
    refine subset_antisymm (hU'c.subset_connectedComponentIn h0U' hMap) ?_
    have hV'sub : V'⊆L.V := subset_closure.trans hV'V
    have hCsub := (isPreconnected_connectedComponentIn :
      IsPreconnected (connectedComponentIn (F ⁻¹' V') 0)).subset_connectedComponentIn
      (mem_connectedComponentIn (hMap h0U'))
      ((connectedComponentIn_subset _ _).trans (preimage_mono hV'sub))
    have hCsub' : connectedComponentIn (F ⁻¹' V') 0⊆L.U := by
      rwa [← hU] at hCsub
    intro z hz
    let w := C₁.ψ z
    have hzU : z∈L.U := hCsub' hz
    have hwD : w∈ball (0:ℂ) 1 := C₁.ψb.mapsTo hzU
    have hwz : C₁.φ w=z := C₁.left z hzU
    have hzPre : z∈F ⁻¹' V' := connectedComponentIn_subset _ _ hz
    obtain ⟨v,hv,hvF⟩ : F z∈V' := hzPre
    have hPow : C₂.ψ (F z)=ω*w^d := by rw [← hwz,hPower w hwD]
    have he : v=ω*w^d := by
      rw [← hPow,← hvF,C₂.right v (ball_subset_ball hrD.2.le hv)]
    have hvn : ‖v‖<r^d := mem_ball_zero_iff.mp hv
    rw [he,norm_mul,hω,one_mul,norm_pow] at hvn
    have hwr : w∈ball (0:ℂ) r := by
      rw [mem_ball_zero_iff]
      exact (pow_lt_pow_iff_left₀ (norm_nonneg _) hr.1.le (by omega : d≠0)).mp hvn
    exact ⟨w,hwr,hwz⟩
  have hV'f : IsPreconnected V'ᶜ :=
    TauCeti.isPreconnected_compl_of_isPreconnected_frontier hV'o hV'J.isConnected.isPreconnected
  have hV'b : Bornology.IsBounded V' := hV'comp.isBounded.subset subset_closure
  let L' : LittleReturn d c n :=
    ⟨U',V',hU'o,hV'o,hU'comp,hU'V',hMap,fun z hz hV=>by
      have hh : F z∈frontier V' := hBoundary ▸ mem_image_of_mem F hz
      exact hh.2 (hV'o.interior_eq.symm ▸ hV),
      fun z hz hz0=>L.noncritical z (hU'U (subset_closure hz)) hz0⟩
  have hOldSub : littleFill L⊆L'.U := by
    intro z hz
    have hzU : z∈L.U := littleFill_subset_U L hz
    have hzF : F z∈V' := hVContains (subset_closure (littleFill_subset_U L (littleFill_return_invariant L hz)))
    have hKc := (actual_littleFill_connected hd hn L hU hVb hVf hSkip h0).isPreconnected
    change z∈U'
    rw [hUeq]
    have hPreK : littleFill L⊆F ⁻¹' V' :=
      fun w hw=>hVContains (subset_closure (littleFill_subset_U L (littleFill_return_invariant L hw)))
    exact (hKc.subset_connectedComponentIn h0 hPreK) hz
  have hSkip' : ∀ z∈L'.U,∀ i:ℕ,0 < i → i < n → (criticalIter d c)^[i] z≠0 := fun z hz=>hSkip z (hU'U (subset_closure hz))
  have hFillEq := actual_little_fill_eq_from_containment hd hn L L' hU hUeq hVc hV'c hVb hV'b hVf hV'f hSkip
    hSkip' h0 hOldSub
  exact ⟨L',C₁,C₂,r,hr,ω,hω,rfl,rfl,hU'cl,hV'cl,hVContains,hU'U,hV'V,hU'fr,hV'fr,
    hU'J,hV'J,hU'd,hV'd,hFullPow,hBoundary,hbdDer,hUeq,hFillEq⟩

end GeneralMultibrot.ActualReturnAnalyticCollars
