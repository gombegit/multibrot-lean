/-
SPDX-License-Identifier: Apache-2.0
Physical regulated-hull exterior chart via inversion at an interior
point. No Mandelbrot or Julia-set local-connectedness assumption.
-/
module

public import GeneralMultibrot.FiniteHullBoundary
public import GeneralMultibrot.PrimitiveExteriorAccess
public import GeneralMultibrot.TauCeti.Analysis.Normed.Field.Inversion
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Tactic.Linarith

@[expose] public section

open Set Filter Topology Function Metric Bornology Complex
open GeneralMultibrot.PrimitiveExteriorAccess
open scoped Classical

namespace GeneralMultibrot.PrimitiveHullInversion

noncomputable section
set_option linter.style.haveILetI false

/-- Inversion of the physical exterior about an interior point,
completed by the image of infinity. -/
def invertedExterior (T : Set ℂ) (p : ℂ) : Set ℂ :=
  insert 0 ((fun z : ℂ=>(z-p)⁻¹) '' Tᶜ)

theorem zero_mem_invertedExterior (T : Set ℂ) (p : ℂ) : 0∈invertedExterior T p :=
  mem_insert _ _

theorem inverted_mem_iff {T : Set ℂ} {p w : ℂ} (hw : w≠0) :
    w∈invertedExterior T p ↔ p+w⁻¹∉T := by
  rw [invertedExterior,mem_insert_iff,TauCeti.image_inv_sub_eq_preimage_add_inv]
  exact or_iff_right hw

theorem inversion_mem_inverted {T : Set ℂ} {p z : ℂ} (_hp : p∈T) (hz : z∉T) :
    (z-p)⁻¹∈invertedExterior T p :=
  mem_insert_of_mem _ ⟨z,hz,rfl⟩

theorem closure_off_hull {T : Set ℂ} {p : ℂ} (hp : p∈interior T) : p∉closure Tᶜ := by
  rw [closure_compl]
  exact not_not.mpr hp

theorem invertedExterior_open {T : Set ℂ} (hT : IsCompact T) (p : ℂ) :
    IsOpen (invertedExterior T p) :=
  TauCeti.isOpen_insert_zero_image_inv_sub hT.isClosed.isOpen_compl
    (by simpa using hT.isBounded : IsBounded Tᶜᶜ)

theorem invertedExterior_bounded {T : Set ℂ} {p : ℂ} (hp : p∈interior T) :
    IsBounded (invertedExterior T p) :=
  (TauCeti.isBounded_image_inv_sub (closure_off_hull hp)).insert 0

theorem invertedExterior_connected {T : Set ℂ} (hT : IsCompact T) {p : ℂ}
    (hp : p∈interior T) (hconn : IsPreconnected Tᶜ) :
    IsConnected (invertedExterior T p) := by
  have hUb : ¬ IsBounded Tᶜ := fun h=>NormedSpace.unbounded_univ ℝ ℂ
    (by simpa using h.union hT.isBounded)
  have hcont : ContinuousOn (fun z : ℂ=>(z-p)⁻¹) Tᶜ :=
    ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz=>
      sub_ne_zero.mpr fun he=>closure_off_hull hp (he ▸ subset_closure hz)
  refine ⟨⟨0,zero_mem_invertedExterior T p⟩,?_⟩
  have himg := hconn.image _ hcont
  refine himg.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
  rw [TauCeti.closure_image_inv_sub hUb]
  exact mem_insert _ _

theorem frontier_invertedExterior {T : Set ℂ} (hT : IsCompact T) {p : ℂ}
    (hp : p∈interior T) :
    frontier (invertedExterior T p)=(fun z : ℂ=>(z-p)⁻¹) '' frontier T := by
  rw [invertedExterior,TauCeti.frontier_insert_zero_image_inv_sub hT.isClosed.isOpen_compl
    (closure_off_hull hp) (by simpa using hT.isBounded : IsBounded Tᶜᶜ),frontier_compl]

theorem frontier_inversion_continuous {T : Set ℂ} {p : ℂ} (hp : p∈interior T) :
    ContinuousOn (fun z : ℂ=>(z-p)⁻¹) (frontier T) :=
  ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun _z hz=>
    sub_ne_zero.mpr fun he=>hz.2 (he.symm ▸ hp)

theorem frontier_invertedExterior_preconnected {T : Set ℂ} (hT : IsCompact T) {p : ℂ}
    (hp : p∈interior T) (hc : IsPreconnected (frontier T)) :
    IsPreconnected (frontier (invertedExterior T p)) := by
  rw [frontier_invertedExterior hT hp]
  exact hc.image _ (frontier_inversion_continuous hp)

theorem frontier_invertedExterior_locallyConnected {T : Set ℂ} (hT : IsCompact T) {p : ℂ}
    (hp : p∈interior T) (hLC : LocallyConnectedSpace (frontier T)) :
    LocallyConnectedSpace (frontier (invertedExterior T p)) := by
  rw [frontier_invertedExterior hT hp]
  letI := hLC
  have hsFront : frontier T⊆T := frontier_subset_closure.trans hT.isClosed.closure_eq.subset
  haveI : CompactSpace (frontier T) :=
    isCompact_iff_compactSpace.mp (hT.of_isClosed_subset isClosed_frontier hsFront)
  let f : frontier T → ℂ := fun z=>(z.val-p)⁻¹
  have hf : Continuous f := (frontier_inversion_continuous hp).domRestrict
  have hR : range f=(fun z : ℂ=>(z-p)⁻¹) '' frontier T := by
    ext w; constructor
    · rintro ⟨⟨z,hz⟩,rfl⟩; exact ⟨z,hz,rfl⟩
    · rintro ⟨z,hz,rfl⟩; exact ⟨⟨z,hz⟩,rfl⟩
  rw [←hR]
  exact GeneralMultibrot.FiniteHullBoundary.locallyConnected_range hf

/-- A normalized disk chart with its boundary extension and actual
continuous inverse on the open image. Existence will be obtained
from normalized Riemann mapping and Carathéodory. -/
structure ExtendedDiskMap (Ω : Set ℂ) where
  g : ℂ→ℂ
  f : ℂ→ℂ
  open_image : IsOpen Ω
  cont : ContinuousOn g (closedBall 0 1)
  invCont : ContinuousOn f Ω
  bij : BijOn g (ball 0 1) Ω
  inv : InvOn f g (ball 0 1) Ω
  zero : g 0=0
  holo : DifferentiableOn ℂ g (ball 0 1)

namespace ExtendedDiskMap
variable {Ω : Set ℂ} (G : ExtendedDiskMap Ω)

/-- The image of the closed disk is exactly the closure of the open
image. This follows from continuity at its boundary and compactness,
not from assumed boundary correspondence. -/
theorem closed_image : G.g '' closedBall 0 1=closure Ω := by
  have hClosed : IsClosed (G.g '' closedBall 0 1) :=
    ((isCompact_closedBall (0:ℂ) 1).image_of_continuousOn G.cont).isClosed
  apply subset_antisymm _ (closure_minimal _ hClosed)
  · rintro w ⟨z,hz,rfl⟩
    have hz' : z∈closure (ball (0:ℂ) 1) := by rw [closure_ball _ one_ne_zero]; exact hz
    haveI : (𝓝[ball (0:ℂ) 1] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz'
    have ht := (G.cont z hz).mono_left
      (nhdsWithin_mono z ball_subset_closedBall)
    exact isClosed_closure.mem_of_tendsto ht (by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact subset_closure (G.bij.mapsTo hu))
  · intro z hz
    obtain ⟨u,hu,hu'⟩ := G.bij.surjOn hz
    exact ⟨u,ball_subset_closedBall hu,hu'⟩

/-- No circle point is sent to the interior image. Otherwise continuous
application of the actual inverse would send the approaching disk
points to two different limits, one on the circle and one inside. -/
theorem boundary_off_image {z : ℂ} (hz : z∈sphere 0 1) : G.g z∉Ω := by
  intro hΩ
  have hzB : z∈closedBall 0 1 := sphere_subset_closedBall hz
  have hz' : z∈closure (ball (0:ℂ) 1) := by rw [closure_ball _ one_ne_zero]; exact hzB
  haveI : (𝓝[ball (0:ℂ) 1] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz'
  have ht := (G.cont z hzB).mono_left (nhdsWithin_mono z ball_subset_closedBall)
  have hinv := (G.invCont (G.g z) hΩ).continuousAt (G.open_image.mem_nhds hΩ)
  have hcomp := hinv.tendsto.comp ht
  have hid : Tendsto (fun u : ℂ=>G.f (G.g u)) (𝓝[ball (0:ℂ) 1] z) (𝓝 z) := by
    have htId : Tendsto id (𝓝[ball (0:ℂ) 1] z) (𝓝 z) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    refine htId.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (G.inv.1 hu).symm
  have hEq := tendsto_nhds_unique hcomp hid
  have hzin : G.f (G.g z)∈ball 0 1 := by
    obtain ⟨u,hu,he⟩ := G.bij.surjOn hΩ
    rw [←he,G.inv.1 hu]
    exact hu
  rw [hEq] at hzin
  exact (not_lt_of_ge (Metric.mem_sphere.mp hz).ge) (Metric.mem_ball.mp hzin)

/-- Boundary of the physical disk chart maps onto the boundary of its
actual open image. Boundary injectivity is not assumed or concluded. -/
theorem boundary_image : G.g '' sphere 0 1=frontier Ω := by
  rw [G.open_image.frontier_eq]
  apply subset_antisymm
  · rintro w ⟨z,hz,rfl⟩
    exact ⟨by rw [←G.closed_image]; exact ⟨z,sphere_subset_closedBall hz,rfl⟩,G.boundary_off_image hz⟩
  · rintro w ⟨hw,hwo⟩
    rw [←G.closed_image] at hw
    obtain ⟨z,hz,rfl⟩ := hw
    have hzs : z∈sphere 0 1 := by
      apply Metric.mem_sphere.mpr
      exact le_antisymm (Metric.mem_closedBall.mp hz) (not_lt.mp fun he=>
        hwo (G.bij.mapsTo (Metric.mem_ball.mpr he)))
    exact ⟨z,hzs,rfl⟩

end ExtendedDiskMap

/-! ## Actual inverted physical exterior homeomorphism -/

def roundExterior : Set ℂ := {w | 1<‖w‖}
def closedExterior : Set ℂ := {w | 1≤‖w‖}

def exteriorMap {T : Set ℂ} {p : ℂ} (G : ExtendedDiskMap (invertedExterior T p)) (w : ℂ) : ℂ :=
  p+(G.g w⁻¹)⁻¹

def exteriorInverse {T : Set ℂ} {p : ℂ} (G : ExtendedDiskMap (invertedExterior T p)) (z : ℂ) : ℂ :=
  (G.f ((z-p)⁻¹))⁻¹

namespace ExtendedDiskMap
variable {T : Set ℂ} {p : ℂ} (G : ExtendedDiskMap (invertedExterior T p))

theorem ext_input_ball {w : ℂ} (hw : w∈roundExterior) : w⁻¹∈ball (0:ℂ) 1 := by
  rw [mem_ball_zero_iff,norm_inv]
  exact inv_lt_one_of_one_lt₀ hw

theorem ext_input_closedBall {w : ℂ} (hw : w∈closedExterior) : w⁻¹∈closedBall (0:ℂ) 1 := by
  rw [mem_closedBall_zero_iff,norm_inv]
  exact inv_le_one_of_one_le₀ hw

theorem ext_w_ne_zero {w : ℂ} (hw : w∈closedExterior) : w≠0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le hw)

theorem disk_nonzero {w : ℂ} (hw : w∈ball (0:ℂ) 1) (hw0 : w≠0) : G.g w≠0 := by
  intro h
  exact hw0 (G.bij.injOn hw (mem_ball_self one_pos) (h.trans G.zero.symm))

theorem ext_g_nonzero {w : ℂ} (hw : w∈closedExterior) : G.g w⁻¹≠0 := by
  by_cases h : w∈roundExterior
  · exact G.disk_nonzero (ext_input_ball h) (inv_ne_zero (ext_w_ne_zero hw))
  · have hnorm : ‖w‖=1 := le_antisymm (not_lt.mp h) hw
    have hs : w⁻¹∈sphere (0:ℂ) 1 := by
      rw [mem_sphere,dist_zero_right,norm_inv,hnorm,inv_one]
    exact fun he=>G.boundary_off_image hs (he.symm ▸ zero_mem_invertedExterior T p)

theorem maps_exterior {w : ℂ} (hw : w∈roundExterior) :
    exteriorMap G w∉T := by
  have hw' : w⁻¹∈ball (0:ℂ) 1 := ext_input_ball hw
  exact (inverted_mem_iff (G.ext_g_nonzero (show w∈closedExterior from (show 1<‖w‖ from hw).le))).mp (G.bij.mapsTo hw')

theorem inverse_mapsTo {z : ℂ} (hp : p∈T) (hz : z∉T) :
    G.f ((z-p)⁻¹)∈ball (0:ℂ) 1 := by
  obtain ⟨u,hu,he⟩ := G.bij.surjOn (inversion_mem_inverted hp hz)
  rw [←he,G.inv.1 hu]
  exact hu

theorem inverse_f_nonzero {z : ℂ} (hp : p∈T) (hz : z∉T) :
    G.f ((z-p)⁻¹)≠0 := by
  intro he
  have hr := G.inv.2 (inversion_mem_inverted hp hz)
  rw [he,G.zero] at hr
  exact (inv_ne_zero (sub_ne_zero.mpr (show z≠p from fun h=>hz (by simpa [h] using hp)))) hr.symm

theorem maps_exteriorInverse {z : ℂ} (hp : p∈T) (hz : z∉T) :
    exteriorInverse G z∈roundExterior := by
  have hnorm := mem_ball_zero_iff.mp (G.inverse_mapsTo hp hz)
  have hpos := norm_pos_iff.mpr (G.inverse_f_nonzero hp hz)
  change 1<‖(G.f ((z-p)⁻¹))⁻¹‖
  rw [norm_inv]
  exact (one_lt_inv₀ hpos).mpr hnorm

theorem exterior_leftInv {w : ℂ} (hw : w∈roundExterior) :
    exteriorInverse G (exteriorMap G w)=w := by
  simp only [exteriorMap,exteriorInverse,add_sub_cancel_left,inv_inv]
  rw [G.inv.1 (ext_input_ball hw),inv_inv]

theorem exterior_rightInv {z : ℂ} (hp : p∈T) (hz : z∉T) :
    exteriorMap G (exteriorInverse G z)=z := by
  simp only [exteriorMap,exteriorInverse,inv_inv]
  rw [G.inv.2 (inversion_mem_inverted hp hz),inv_inv,add_sub_cancel]

theorem exterior_continuousOn : ContinuousOn (exteriorMap G) closedExterior := by
  have hI : ContinuousOn Inv.inv closedExterior := continuousOn_id.inv₀
    (fun w hw=>ext_w_ne_zero hw)
  have hG : ContinuousOn (fun w=>G.g w⁻¹) closedExterior :=
    G.cont.comp hI (fun w=>ext_input_closedBall)
  exact continuousOn_const.add (hG.inv₀ (fun w=>G.ext_g_nonzero))

theorem exteriorInverse_continuousOn (hp : p∈T) :
    ContinuousOn (exteriorInverse G) Tᶜ := by
  have hI : ContinuousOn (fun z : ℂ=>(z-p)⁻¹) Tᶜ :=
    (continuousOn_id.sub continuousOn_const).inv₀ (fun z hz=>
      sub_ne_zero.mpr (show z≠p from fun he=>hz (by simpa [he] using hp)))
  have hF := G.invCont.comp hI (fun z hz=>inversion_mem_inverted hp hz)
  exact hF.inv₀ (fun z hz=>G.inverse_f_nonzero hp hz)

/-- Actual homeomorphism of the whole round exterior to the whole
physical exterior of T. -/
def exteriorHomeo (hp : p∈T) : ↥roundExterior ≃ₜ ↥(Tᶜ) where
  toFun w := ⟨exteriorMap G w,G.maps_exterior w.property⟩
  invFun z := ⟨exteriorInverse G z,G.maps_exteriorInverse hp z.property⟩
  left_inv w := Subtype.ext (G.exterior_leftInv w.property)
  right_inv z := Subtype.ext (G.exterior_rightInv hp z.property)
  continuous_toFun :=
    ((G.exterior_continuousOn.mono (show roundExterior⊆closedExterior from fun w hw=>(show 1<‖w‖ from hw).le)).domRestrict).subtype_mk _
  continuous_invFun := (G.exteriorInverse_continuousOn hp).domRestrict.subtype_mk _

/-- Every physical circle point lands on the actual frontier of T,
and every point of that frontier is attained. No injectivity at
height zero is assumed. -/
theorem exterior_boundary_image (hT : IsCompact T) (hp : p∈interior T) :
    exteriorMap G '' sphere 0 1=frontier T := by
  have hF : G.g '' sphere 0 1=(fun z : ℂ=>(z-p)⁻¹) '' frontier T :=
    G.boundary_image.trans (frontier_invertedExterior hT hp)
  apply subset_antisymm
  · rintro _ ⟨w,hw,rfl⟩
    have hw' : w⁻¹∈sphere (0:ℂ) 1 :=
      TauCeti.bijOn_inv_sphere_one.mapsTo hw
    have he : G.g w⁻¹∈(fun z : ℂ=>(z-p)⁻¹) '' frontier T := by
      rw [←hF]
      exact ⟨w⁻¹,hw',rfl⟩
    obtain ⟨z,hz,he⟩ := he
    unfold exteriorMap
    rw [←he,inv_inv,add_sub_cancel]
    exact hz
  · intro z hz
    have he : (z-p)⁻¹∈G.g '' sphere 0 1 := by rw [hF]; exact ⟨z,hz,rfl⟩
    obtain ⟨w,hw,he⟩ := he
    have hw' : w⁻¹∈sphere (0:ℂ) 1 := TauCeti.bijOn_inv_sphere_one.mapsTo hw
    refine ⟨w⁻¹,hw',?_⟩
    unfold exteriorMap
    rw [inv_inv,he,inv_inv,add_sub_cancel]

/-- The actual exterior map is proper towards infinity, uniformly in
the argument. This is derived from continuity of the normalized disk
map at its centre, rather than postulated as a ray bound. -/
theorem exterior_top (R : ℝ) : ∃ S : ℝ, ∀ w : ℂ, S<‖w‖ → R<‖exteriorMap G w‖ := by
  let M := max 0 R+‖p‖+1
  have hM : 0<M := by dsimp [M]; linarith [le_max_left (0:ℝ) R,norm_nonneg p]
  have hc : ContinuousAt G.g 0 :=
    (G.cont 0 (mem_closedBall_self zero_le_one)).continuousAt
      (mem_of_superset (ball_mem_nhds 0 one_pos) ball_subset_closedBall)
  have hn : G.g ⁻¹' ball 0 M⁻¹∈𝓝 (0:ℂ) :=
    hc.preimage_mem_nhds (by rw [G.zero]; exact ball_mem_nhds _ (inv_pos.mpr hM))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨max 1 δ⁻¹,fun w hw=>?_⟩
  have hw₁ : 1<‖w‖ := (le_max_left _ _).trans_lt hw
  have hwδ : δ⁻¹<‖w‖ := (le_max_right _ _).trans_lt hw
  have hwI : w⁻¹∈ball (0:ℂ) δ := by
    rw [mem_ball_zero_iff,norm_inv,inv_lt_comm₀ (norm_pos_iff.mpr
      (ext_w_ne_zero hw₁.le)) hδ] 
    exact hwδ
  have hSmall := mem_ball_zero_iff.mp (hδ' hwI)
  have hPos : 0<‖G.g w⁻¹‖ := norm_pos_iff.mpr (G.ext_g_nonzero (show w∈closedExterior from hw₁.le))
  have hLarge : M<‖(G.g w⁻¹)⁻¹‖ := by
    rw [norm_inv]
    exact (lt_inv_comm₀ hM hPos).mpr hSmall
  have hTriangle := norm_add_le (-p) (p+(G.g w⁻¹)⁻¹)
  rw [neg_add_cancel_left,norm_neg] at hTriangle
  change R<‖p+(G.g w⁻¹)⁻¹‖
  dsimp [M] at hLarge
  linarith [le_max_right (0:ℝ) R]

end ExtendedDiskMap

/-! ## Exact positive strip covering and normalized deck fibers -/

def stripComplex (q : ℝ×ℝ) : ℂ := ⟨q.1,2*Real.pi*q.2⟩
def stripExp (q : ℝ×ℝ) : ℂ := exp (stripComplex q)

theorem continuous_stripComplex : Continuous stripComplex := by
  have he : stripComplex = (fun q : ℝ×ℝ=>(q.1:ℂ)+((2*Real.pi*q.2:ℝ):ℂ)*I) := by
    funext q
    apply Complex.ext <;> simp [stripComplex]
  rw [he]
  fun_prop

theorem continuous_stripExp : Continuous stripExp := continuous_exp.comp continuous_stripComplex

theorem stripExp_norm (q : ℝ×ℝ) : ‖stripExp q‖=Real.exp q.1 := by
  rw [stripExp,norm_exp]
  rfl

theorem stripExp_fibers (a b x y : ℝ) :
    stripExp (x,a)=stripExp (y,b) ↔ x=y ∧ ∃ n : ℤ,b=a+n := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h.symm
    have hre := congrArg Complex.re hn
    have him := congrArg Complex.im hn
    simp [stripComplex] at hre him
    have hpi : Real.pi≠0 := Real.pi_ne_zero
    refine ⟨hre.symm,n,?_⟩
    apply (mul_left_cancel₀ (show 2*Real.pi≠0 by positivity))
    linarith [him]
  · rintro ⟨rfl,n,rfl⟩
    apply Eq.symm
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨n,Complex.ext ?_ ?_⟩
    · simp [stripComplex]
    · simp [stripComplex]; ring

theorem stripExp_period (x a : ℝ) (n : ℤ) : stripExp (x,a+n)=stripExp (x,a) :=
  ((stripExp_fibers a (a+n) x x).mpr ⟨rfl,n,rfl⟩).symm

theorem stripExp_maps_positive {q : ℝ×ℝ} (hq : 0<q.1) : stripExp q∈roundExterior := by
  change 1<‖stripExp q‖
  rw [stripExp_norm]
  exact Real.one_lt_exp_iff.mpr hq

theorem stripExp_maps_nonnegative {q : ℝ×ℝ} (hq : 0≤q.1) : stripExp q∈closedExterior := by
  change 1≤‖stripExp q‖
  rw [stripExp_norm]
  exact Real.one_le_exp_iff.mpr hq

theorem stripExp_onto {w : ℂ} (hw : w≠0) :
    ∃ q : ℝ×ℝ, q.1=Real.log ‖w‖ ∧ stripExp q=w := by
  let q : ℝ×ℝ := ((log w).re,(log w).im/(2*Real.pi))
  refine ⟨q,log_re _,?_⟩
  unfold stripExp
  have hq : stripComplex q=log w := by
    apply Complex.ext
    · rfl
    · change 2*Real.pi*((log w).im/(2*Real.pi))=(log w).im
      field_simp
  rw [hq,exp_log hw]

/-- The positive real-height strip is homeomorphic to the exact
preimage of the physical round exterior under the ordinary exp map. -/
def positiveScaleHomeo :
    {q : ℝ×ℝ // 0<q.1} ≃ₜ ↥(Complex.exp ⁻¹' roundExterior) where
  toFun q := ⟨stripComplex q.val,stripExp_maps_positive q.property⟩
  invFun z := ⟨(z.val.re,z.val.im/(2*Real.pi)),
    (Real.one_lt_exp_iff.mp (by
      have h : 1<‖exp z.val‖ := z.property
      rwa [norm_exp] at h))⟩
  left_inv q := Subtype.ext (by
    apply Prod.ext
    · rfl
    · change (2*Real.pi*q.val.2)/(2*Real.pi)=q.val.2
      field_simp)
  right_inv z := Subtype.ext (by
    apply Complex.ext
    · rfl
    · change 2*Real.pi*(z.val.im/(2*Real.pi))=z.val.im
      field_simp)
  continuous_toFun := (continuous_stripComplex.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((continuous_re.comp continuous_subtype_val).prodMk
      ((continuous_im.comp continuous_subtype_val).div_const (2*Real.pi))).subtype_mk _

theorem positive_strip_round_cover :
    IsCoveringMap (fun q : {q : ℝ×ℝ // 0<q.1}=>
      (⟨stripExp q.val,stripExp_maps_positive q.property⟩ : roundExterior)) := by
  have hsub : roundExterior⊆({0}:Set ℂ)ᶜ := fun z hz=>
    norm_pos_iff.mp (zero_lt_one.trans (show 1<‖z‖ from hz))
  have hcov := (Complex.isCoveringMapOn_exp.mono hsub).isCoveringMap_restrictPreimage
  exact hcov.comp_homeomorph positiveScaleHomeo

/-- The actual physical exterior chart, composed from the normalized
disk map and the true exponential covering. Its boundary continuity,
uniform top escape, exact fibers and surjectivity are all proved. -/
def exteriorStripMap {T : Set ℂ} {p : ℂ} (G : ExtendedDiskMap (invertedExterior T p))
    (q : ℝ×ℝ) : ℂ := exteriorMap G (stripExp q)

theorem exterior_strip_of_disk_map {T : Set ℂ} {p : ℂ} (hT : IsCompact T)
    (hp : p∈interior T) (G : ExtendedDiskMap (invertedExterior T p)) :
    ExteriorStrip T (exteriorStripMap G) := by
  refine ⟨G.exterior_continuousOn.comp continuous_stripExp.continuousOn
    (fun q hq=>stripExp_maps_nonnegative hq.1),?_,?_,?_,?_⟩
  · intro x θ n
    change exteriorMap G (stripExp (x,θ+n))=exteriorMap G (stripExp (x,θ))
    rw [stripExp_period]
  · intro x θ hx
    exact G.maps_exterior (stripExp_maps_positive hx)
  · intro θ
    have hw : stripExp (0,θ)∈sphere (0:ℂ) 1 := by
      rw [Metric.mem_sphere,dist_zero_right,stripExp_norm,Real.exp_zero]
    have hmem : exteriorMap G (stripExp (0,θ))∈frontier T := by
      rw [←G.exterior_boundary_image hT hp]
      exact ⟨_,hw,rfl⟩
    exact frontier_subset_closure.trans hT.isClosed.closure_eq.subset hmem
  · intro R
    obtain ⟨S,hS⟩ := G.exterior_top R
    have hpos : 0<max S 1 := zero_lt_one.trans_le (le_max_right _ _)
    refine ⟨Real.log (max S 1)+1,fun x θ hx=>hS _ ?_⟩
    rw [stripExp_norm]
    have hgt := Real.exp_lt_exp.mpr (show Real.log (max S 1)<x by linarith)
    rw [Real.exp_log hpos] at hgt
    exact (le_max_left S 1).trans_lt hgt

theorem exterior_strip_positive_fibers {T : Set ℂ} {p : ℂ} (hp : p∈T)
    (G : ExtendedDiskMap (invertedExterior T p)) {a b x y : ℝ} (hx : 0<x) (hy : 0<y) :
    exteriorStripMap G (x,a)=exteriorStripMap G (y,b) ↔ x=y ∧ ∃ n : ℤ,b=a+n := by
  rw [←stripExp_fibers]
  constructor
  · intro he
    let u : roundExterior := ⟨stripExp (x,a),stripExp_maps_positive hx⟩
    let v : roundExterior := ⟨stripExp (y,b),stripExp_maps_positive hy⟩
    exact congrArg Subtype.val ((G.exteriorHomeo hp).injective (Subtype.ext he : G.exteriorHomeo hp u=G.exteriorHomeo hp v))
  · exact congrArg (exteriorMap G)

theorem exterior_strip_onto {T : Set ℂ} {p : ℂ} (hp : p∈T)
    (G : ExtendedDiskMap (invertedExterior T p)) :
    ∀ z∉T, ∃ q : ℝ×ℝ, 0<q.1 ∧ exteriorStripMap G q=z := by
  intro z hz
  obtain ⟨w,hw⟩ := (G.exteriorHomeo hp).surjective ⟨z,hz⟩
  have hwpos : 1<‖(w:ℂ)‖ := w.property
  obtain ⟨q,hq,he⟩ := stripExp_onto (norm_pos_iff.mp (zero_lt_one.trans hwpos))
  exact ⟨q,by rw [hq]; exact Real.log_pos hwpos,
    by unfold exteriorStripMap; rw [he]; exact congrArg Subtype.val hw⟩

theorem exterior_strip_cover {T : Set ℂ} {p : ℂ} (hT : IsCompact T)
    (hp : p∈interior T) (G : ExtendedDiskMap (invertedExterior T p)) :
    IsCoveringMap (fun q : {q : ℝ×ℝ // 0<q.1}=>
      (⟨exteriorStripMap G q.val,(exterior_strip_of_disk_map hT hp G).out _ _ q.property⟩ : ↥(Tᶜ))) :=
  positive_strip_round_cover.homeomorph_comp (G.exteriorHomeo (interior_subset hp))

theorem exterior_strip_boundary_onto {T : Set ℂ} {p : ℂ} (hT : IsCompact T)
    (hp : p∈interior T) (G : ExtendedDiskMap (invertedExterior T p)) :
    ∀ z∈frontier T, ∃ θ : ℝ, exteriorStripMap G (0,θ)=z := by
  intro z hz
  rw [←G.exterior_boundary_image hT hp] at hz
  obtain ⟨w,hw,he⟩ := hz
  have hn : ‖w‖=1 := by simpa [dist_zero_right] using Metric.mem_sphere.mp hw
  obtain ⟨q,hq,hqw⟩ := stripExp_onto (norm_pos_iff.mp (by rw [hn]; exact one_pos))
  have hx : q.1=0 := by rw [hq,hn,Real.log_one]
  refine ⟨q.2,?_⟩
  change exteriorMap G (stripExp (0,q.2))=z
  rw [←hx,Prod.eta,hqw,he]

end
end GeneralMultibrot.PrimitiveHullInversion
