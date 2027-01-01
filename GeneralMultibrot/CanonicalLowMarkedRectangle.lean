/-
Private general-degree Multibrot.
Actual canonical ideal-line coordinates inherit the precise ordinary
fan-sector interval. Compact real subintervals separated from the outer
marks admit an entire canonical low rectangle projecting into the
physical avoidance domain. This provides the genuine finite side-trivial
or hop replacement region, with both endpoints in the same unwrapped
deck interval.
-/
module
public import GeneralMultibrot.CanonicalOrdinaryBoundaryOrder
public import GeneralMultibrot.CanonicalActualFinerRayMarking
public import GeneralMultibrot.CanonicalFanHop

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ExteriorWinding (exterior)

def lowRect (a b τ : ℝ) : Set ℂ := {z|z.re∈Icc a b ∧ z.im∈Ioo 0 τ}

lemma lowRect_convex (a b τ : ℝ) : Convex ℝ (lowRect a b τ) :=
  ((convex_Icc a b).linear_preimage Complex.reLm).inter
    ((convex_Ioo 0 τ).linear_preimage Complex.imLm)

/-- Uniformity on a compact marked boundary interval follows from the
actual pointwise boundary limit in the unwrapped canonical strip. -/
lemma low_rect_log_window {h : ℝ} {l : ℂ→ℂ} {b : ℝ→ℝ}
    (hl : ∀ x : ℝ,Tendsto l (𝓝[S h] (x:ℂ)) (𝓝 ((b x:ℂ)*Complex.I)))
    {a c A B ε : ℝ} (hε : 0<ε)
    (hb : ∀ x∈Icc a c,b x∈Ioo A B) :
    ∃ τ>0,∀ z∈S h,z∈lowRect a c τ→(l z).re<ε∧(l z).im∈Ioo A B := by
  let Q : Set ℂ := {z|z.re<ε∧z.im∈Ioo A B}
  have hQ : IsOpen Q := (isOpen_lt continuous_re continuous_const).inter (isOpen_Ioo.preimage continuous_im)
  let C : Set ℂ := Complex.ofReal '' Icc a c
  have hC : IsCompact C := isCompact_Icc.image continuous_ofReal
  let N : Set ℂ := interior ((l⁻¹' Q)∪(S h)ᶜ)
  have hCN : C⊆N := by
    rintro z ⟨x,hx,rfl⟩
    have hxQ : ((b x:ℂ)*Complex.I)∈Q := by
      change ((b x:ℂ)*Complex.I).re<ε∧((b x:ℂ)*Complex.I).im∈Ioo A B
      simpa using And.intro hε (hb x hx)
    have he := (hl x).eventually (hQ.mem_nhds hxQ)
    obtain ⟨V,hV,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
    apply mem_interior_iff_mem_nhds.mpr
    refine mem_of_superset hV fun w hw=>?_ 
    by_cases hwS : w∈S h
    · exact Or.inl (hsub ⟨hw,hwS⟩)
    · exact Or.inr hwS
  obtain ⟨τ,hτ,hτN⟩ := hC.exists_thickening_subset_open isOpen_interior hCN
  refine ⟨τ,hτ,fun z hz hzR=>?_⟩
  have hzt : z∈Metric.thickening τ C := by
    refine Metric.mem_thickening_iff.mpr ⟨(z.re:ℂ),⟨z.re,hzR.1,rfl⟩,?_⟩
    rw [dist_eq_norm,show z-(z.re:ℂ)=(z.im:ℂ)*Complex.I by
      exact Complex.ext (by simp) (by simp),norm_mul,norm_I,mul_one,norm_real,
      Real.norm_of_nonneg hzR.2.1.le]
    exact hzR.2.2
  exact (interior_subset (hτN hzt)).resolve_right (fun he=>he hz)

/-- A uniform actual round low collar over an angular interval transfers
to a whole low rectangle in the canonical universal strip. Its side
coordinates are real lifts, not merely circular labels. -/
theorem canonical_fan_low_rectangle {A Y D : Set ℂ} {ψ ξ P l : ℂ→ℂ}
    (E : ExteriorPair A ψ ξ) (hYA : Y⊆Aᶜ) {h : ℝ}
    (hP : MapsTo P (S h) Y)
    (hle : ∀ z∈S h,exp (l z)=ξ (P z))
    {b : ℝ→ℝ} (hl : ∀ x : ℝ,Tendsto l (𝓝[S h] (x:ℂ)) (𝓝 ((b x:ℂ)*Complex.I)))
    {a c A₀ B₀ δ : ℝ} (hδ : 0<δ)
    (hb : ∀ x∈Icc a c,b x∈Ioo A₀ B₀)
    (hD : ∀ t∈Icc A₀ B₀,∀ s : ℝ,1<s→s<1+δ→ψ ((s:ℂ)*exp ((t:ℂ)*Complex.I))∈D) :
    ∃ τ>0,∀ z∈S h,z∈lowRect a c τ→P z∈D := by
  let ε := Real.log (1+δ)
  have hε : 0<ε := Real.log_pos (by linarith)
  obtain ⟨τ,hτ,hwindow⟩ := low_rect_log_window hl hε hb
  refine ⟨τ,hτ,fun z hz hzR=>?_⟩
  have hWin := hwindow z hz hzR
  have hθ : 1<‖ξ (P z)‖ := E.theta_maps (hYA (hP hz))
  have heq : ξ (P z)=((Real.exp (l z).re):ℂ)*exp (((l z).im:ℂ)*Complex.I) := by
    rw [←hle _ hz,Complex.ofReal_exp,←exp_add,Complex.re_add_im]
  have hs : 1<Real.exp (l z).re := by rw [←norm_exp,hle _ hz]; exact hθ
  have hsd : Real.exp (l z).re<1+δ := by
    have ht := Real.exp_lt_exp.mpr hWin.1
    rwa [Real.exp_log (by linarith : 0<1+δ)] at ht
  rw [←E.right _ (hYA (hP hz)),heq]
  exact hD _ ⟨hWin.2.1.le,hWin.2.2.le⟩ _ hs hsd

/-- Actual finite segment replacement in a canonical low rectangle.
The endpoints are the actual lift endpoints (not arbitrary points
having the same projected phase). The connector is inside the convex
marked rectangle and projected into D. -/
theorem replace_gap_canonical_rectangle {X : Type*} [TopologicalSpace X]
    {h : ℝ} (hh : 0<h) {p : S h→X} (hp : Continuous p)
    {x y : X} (γ : Path x y) {s t : I} {z w : S h}
    (seg : Path z w) (hx : γ s=p z) (hy : γ t=p w)
    (lift_eq : (seg.map hp).cast hx hy=γ.subpath s t)
    {a b τ : ℝ} (hz : (z:ℂ)∈lowRect a b τ) (hw : (w:ℂ)∈lowRect a b τ)
    {D : Set X} (hP : ∀ q : S h,(q:ℂ)∈lowRect a b τ→p q∈D)
    (hstart : ∀ u∈Icc 0 s,γ u∈D) (hend : ∀ u∈Icc t 1,γ u∈D) :
    ∃ β : Path x y,(∀ u,β u∈D)∧γ.Homotopic β := by
  haveI : ContractibleSpace (S h) := (CanonicalStripAutomorphism.convex_S h).contractibleSpace
    ⟨(z:ℂ),z.2⟩
  let L : Set (S h) := Subtype.val⁻¹' lowRect a b τ
  have hC : Convex ℝ (S h∩lowRect a b τ) := (CanonicalStripAutomorphism.convex_S h).inter (lowRect_convex a b τ)
  have hL' : IsPathConnected (S h∩lowRect a b τ) :=
    hC.isPathConnected ⟨(z:ℂ),⟨z.2,hz⟩⟩
  have hEq : (Subtype.val : S h→ℂ)⁻¹' (S h∩lowRect a b τ)=L := by
    ext q; exact ⟨fun he=>he.2,fun he=>⟨q.2,he⟩⟩
  have hL : IsPathConnected L := hEq ▸ hL'.preimage_coe inter_subset_left
  exact replace_gap_via_collar hp γ seg hx hy lift_eq hL hz hw (fun q hq=>hP q hq) hstart hend

end GeneralMultibrot.CanonicalFullContinuum
