/-
SPDX-License-Identifier: Apache-2.0
Actual lift of the entire genuine positive exterior coordinate strip to the
universal plane of the disk complement. The lift is open and has exact
marked ray stem. Finite canonical angular separation gives a true
cut-free open slab on either side of that stem.
-/
module
public import GeneralMultibrot.PrimitiveCanonicalLiftedCuts
public import GeneralMultibrot.PrimitiveFreeSideAccess

@[expose] public section
open Set Filter Topology Metric Function Complex
open scoped Classical
open GeneralMultibrot.PrimitiveHullExterior GeneralMultibrot.PrimitiveExteriorAccess
open GeneralMultibrot.PrimitiveFiniteCutSystem GeneralMultibrot.PrimitiveCanonicalLiftedCuts
open GeneralMultibrot.PrimitiveLiftedLines GeneralMultibrot.PrimitiveLineSimultaneous
open GeneralMultibrot.PrimitiveFreeSideAccess

namespace GeneralMultibrot.PrimitiveCanonicalStripLift
noncomputable section
set_option maxHeartbeats 5000000

def Strip : Set (ℝ×ℝ) := {z|0<z.1}

theorem strip_open : IsOpen Strip := isOpen_lt continuous_const continuous_fst

theorem strip_convex : Convex ℝ Strip := by
  have he : Strip=Ioi (0:ℝ) ×ˢ (univ : Set ℝ) := by ext z;simp [Strip]
  rw [he]
  exact (convex_Ioi _).prod convex_univ

variable {T D : Set ℂ} (X : ActualHullExterior T) (hDT : D⊆T)

def projStrip : C(Strip,↥(Dᶜ)) := by
  have h : Continuous (fun q : Strip=>X.Ψ q.val) :=
    (X.strip.absolute_height_continuous.comp continuous_subtype_val).congr (fun q=>by
      change X.Ψ (|q.val.1|,q.val.2)=X.Ψ q.val
      rw [abs_of_pos q.property])
  exact ⟨fun q=>⟨X.Ψ q.val,fun h=>X.strip.out _ _ q.property (hDT h)⟩,h.subtype_mk _⟩

/-- Openness of a lift follows from openness of its projection and local
injectivity of the target covering. No global extension of the exterior
chart or analyticity of the universal covering is needed. -/
theorem open_of_open_comp {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    {f : A→B} {p : B→C} (hf : Continuous f) (hp : Continuous p)
    (hI : IsLocallyInjective p) (hOpen : IsOpenMap (p ∘ f)) : IsOpenMap f := by
  intro U hU
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨x,hx,rfl⟩
  obtain ⟨V,hV,hxV,hVi⟩ := hI (f x)
  let W := V∩p ⁻¹' ((p ∘ f) '' (U∩f ⁻¹' V))
  have hWo : IsOpen W := hV.inter ((hOpen _ (hU.inter (hV.preimage hf))).preimage hp)
  refine ⟨W,?_,hWo,⟨hxV,⟨x,⟨hx,hxV⟩,rfl⟩⟩⟩
  rintro z ⟨hz,⟨y,hy,he⟩⟩
  exact ⟨y,hy.1,hVi hy.2 hz he⟩

/-- Genuine open physical exterior map to the complement of the marked
disks, from the actual positive strip cover and the open domain inclusion. -/
theorem projStrip_open (hT : IsClosed T) : IsOpenMap (projStrip X hDT) := by
  let J : ↥(Tᶜ)→↥(Dᶜ) := fun z=>⟨z.val,fun h=>z.property (hDT h)⟩
  have hJ : IsOpenMap J := by
    intro U hU
    have hEq : J '' U=Subtype.val ⁻¹' (Subtype.val '' U) := by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩;exact ⟨w,hw,rfl⟩
      · rintro ⟨w,hw,he⟩;exact ⟨w,hw,Subtype.ext he⟩
    rw [hEq]
    exact ((hT.isOpen_compl.isOpenEmbedding_subtypeVal).isOpenMap _ hU).preimage continuous_subtype_val
  exact hJ.comp X.cover.isLocalHomeomorph.isOpenMap

def stem (θ : ℝ) (t : ℝ) : Strip := ⟨(Real.exp t,θ),Real.exp_pos t⟩

theorem stem_cont (θ : ℝ) : Continuous (stem θ) := (Real.continuous_exp.prodMk continuous_const).subtype_mk _

/-- Actual open lift of the exterior strip with a fully prescribed lifted
canonical ray stem. -/
theorem actual_strip_lift (hT : IsClosed T) (hD : IsClosed D)
    (P : ℂ→↥(Dᶜ)) (hP : IsCoveringMap P)
    (a : canonicalAngles X.Ψ D) (k : ℂ≃ₜℂ)
    (hk : ∀ t : ℝ,P (k (t:ℂ))=baseCut X hDT a t) :
    ∃ χ : C(Strip,ℂ),IsOpenMap χ∧(∀ q,P (χ q)=projStrip X hDT q)∧
      ∀ t : ℝ,χ (stem a.val t)=k (t:ℂ) := by
  let q₀ := stem a.val 0
  letI : ContractibleSpace Strip := strip_convex.contractibleSpace ⟨q₀.val,q₀.property⟩
  letI : SimplyConnectedSpace Strip := inferInstance
  letI : LocallyPathConnectedSpace Strip := strip_open.locallyPathConnectedSpace
  have h0 : P (k 0)=projStrip X hDT q₀ := by simpa [q₀,stem,projStrip,baseCut] using hk 0
  obtain ⟨χ,hχ,hχu⟩ := hP.existsUnique_continuousMap_lifts (projStrip X hDT) q₀ (k 0) h0
  have hχOpen : IsOpenMap χ := by
    apply open_of_open_comp χ.continuous hP.continuous hP.isLocalHomeomorph.isLocallyInjective
    rw [hχ.2]
    exact projStrip_open X hDT hT
  let f : C(ℝ,↥(Dᶜ)) := ⟨baseCut X hDT a,(baseCut_closedEmbedding X hDT hD a).continuous⟩
  let L : C(ℝ,ℂ) := χ.comp ⟨stem a.val,stem_cont _⟩
  let K : C(ℝ,ℂ) := ⟨fun t=>k (t:ℂ),k.continuous.comp continuous_ofReal⟩
  obtain ⟨G,hG,hGu⟩ := hP.existsUnique_continuousMap_lifts f 0 (k 0) (by change P (k 0)=baseCut X hDT a 0;simpa using hk 0)
  have hL : L=G := hGu _ ⟨hχ.1,funext fun t=>congrFun hχ.2 (stem a.val t)⟩
  have hK : K=G := hGu _ ⟨by simp [K],funext hk⟩
  exact ⟨χ,hχOpen,fun q=>congrFun hχ.2 q,fun t=>congrArg (fun A : C(ℝ,ℂ)=>A t) (hL.trans hK.symm)⟩

/-- There is genuine positive angular separation from all other canonical
angles modulo a full turn. This uses finiteness only, not any spacing
estimate or center-specific combinatorics. -/
theorem actual_canonical_angle_gap (hFin : (canonicalAngles X.Ψ D).Finite) (a : canonicalAngles X.Ψ D) :
    ∃ η>0,η<1∧∀ (b : canonicalAngles X.Ψ D) (n : ℤ),
      |b.val+(n:ℝ)-a.val|<η→b.val+(n:ℝ)=a.val := by
  letI : Finite (canonicalAngles X.Ψ D) := hFin.to_subtype
  let S : Set ℝ := (range (fun z : canonicalAngles X.Ψ D×↥(Icc (-2:ℤ) 2)=>z.1.val+(z.2.val:ℝ)))\{a.val}
  have hSf : S.Finite := (finite_range _).subset diff_subset
  have hSa : a.val∉S := fun h=>h.2 (mem_singleton _)
  obtain ⟨ε,hε,hεB⟩ := Metric.isOpen_iff.1 hSf.isClosed.isOpen_compl a.val hSa
  let η := min (ε/2) (1/2)
  have hη : 0<η := lt_min (half_pos hε) (by norm_num)
  refine ⟨η,hη,(min_le_right _ _).trans_lt (by norm_num),fun b n h=>?_⟩
  by_contra he
  have hnR : (-2:ℝ)≤(n:ℝ)∧(n:ℝ)≤2 := by
    have hu := abs_lt.1 h
    constructor <;> linarith [a.property.2.1,a.property.2.2,b.property.2.1,b.property.2.2,min_le_right (ε/2) (1/2)]
  have hn : n∈Icc (-2:ℤ) 2 := ⟨by exact_mod_cast hnR.1,by exact_mod_cast hnR.2⟩
  have hs : b.val+(n:ℝ)∈S := ⟨⟨(b,⟨n,hn⟩),rfl⟩,fun h=>he (mem_singleton_iff.1 h)⟩
  have hBall : b.val+(n:ℝ)∈ball a.val ε := by
    rw [mem_ball,Real.dist_eq]
    exact h.trans ((min_le_left _ _).trans_lt (by linarith))
  exact hεB hBall hs

/-- Points in the actual narrow positive strip with noncentral angle cannot
lie over any canonical positive cut, by the exact modulo-one fibers. -/
theorem strip_gap_avoids_cut {a : canonicalAngles X.Ψ D} {η : ℝ}
    (hGap : ∀ (b : canonicalAngles X.Ψ D) (n : ℤ),|b.val+(n:ℝ)-a.val|<η→b.val+(n:ℝ)=a.val)
    {q : Strip} (hNear : |q.val.2-a.val|<η) (hNe : q.val.2≠a.val) :
    X.Ψ q.val ∉ ⋃ b : canonicalAngles X.Ψ D,positiveRay X.Ψ b.val := by
  intro h
  obtain ⟨b,t,ht,he⟩ := mem_iUnion.1 h
  obtain ⟨_,n,hn⟩ := (X.fibers b.val q.val.2 t q.val.1 ht q.property).1 he
  exact hNe (hn.trans (hGap b n (hn.symm ▸ hNear)))

end
end GeneralMultibrot.PrimitiveCanonicalStripLift
