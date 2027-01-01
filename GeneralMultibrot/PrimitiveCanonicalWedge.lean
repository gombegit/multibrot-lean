/-
SPDX-License-Identifier: Apache-2.0
Actual cut-free lower wedge on either physical side of a canonical lifted
ray. The wedge lands on its genuine disk foot, lies in a specified physical
outer collar neighborhood, and its lifted endpoint is joined inside that
same collar to a genuinely low point of the original ray stem.
-/
module
public import GeneralMultibrot.PrimitiveCanonicalSideStrip
public import GeneralMultibrot.PrimitiveHorizontalGluing

@[expose] public section
open Set Filter Topology Metric Function Complex
open scoped Classical
open GeneralMultibrot.PrimitiveCanonicalStripLift GeneralMultibrot.PrimitiveCanonicalSideStrip
open GeneralMultibrot.PrimitiveCanonicalLiftedCuts GeneralMultibrot.PrimitiveLiftedLines
open GeneralMultibrot.PrimitiveLineSimultaneous GeneralMultibrot.PrimitiveFreeSideAccess
open GeneralMultibrot.PrimitiveHullExterior GeneralMultibrot.PrimitiveFiniteCutSystem
open GeneralMultibrot.PrimitiveHorizontalGluing GeneralMultibrot.PrimitiveExteriorAccess

namespace GeneralMultibrot.PrimitiveCanonicalWedge
noncomputable section
set_option maxHeartbeats 5000000

/-- Upgrade the actual side access to the entire marked component of the
complement of every other proper line, based at the standardized stem. -/
theorem actual_maximal_side_access {ι : Type*} (e : ι→(ℂ≃ₜℂ)) (hLF : LocallyFinite (line e))
    (hDisj : ∀ i j,i≠j→Disjoint (line e i) (line e j)) {x z : ℂ} {i : ι}
    (hzi : z∈line e i) (hz : z∈closure (connectedComponentIn (Free e) x)) :
    let W := connectedComponentIn (Clear e {i}) (e i 0)
    (W∩positive e i⊆connectedComponentIn (Free e) x)∨(W∩negative e i⊆connectedComponentIn (Free e) x) := by
  obtain ⟨W,hWo,hWc,hLW,hWS,hSide⟩ := actual_full_side_access e hLF hDisj hzi hz
  let V := connectedComponentIn (Clear e {i}) (e i 0)
  have h0 : e i 0∈line e i := by simp [line]
  have hWV : W⊆V := hWc.subset_connectedComponentIn (hLW h0) hWS
  have hVo : IsOpen V := (clear_open e hLF _).connectedComponentIn
  have hVc : IsPreconnected V := isPreconnected_connectedComponentIn
  have hLV : line e i⊆V := hLW.trans hWV
  have hVS : V⊆Clear e {i} := connectedComponentIn_subset _ _
  obtain ⟨hVP,hVN⟩ := sides_preconnected e hVo hVc i hLV
  obtain ⟨⟨p,hpW,hpP⟩,⟨n,hnW,hnN⟩⟩ := neighborhood_both_sides e hWo (hLW h0) h0
  have hFree {S : Set ℂ} (hSV : S⊆V) (hS : Disjoint S (line e i)) : S⊆Free e := by
    intro y hy h
    obtain ⟨j,hj⟩ := mem_iUnion.1 h
    have he : j=i := Finset.mem_singleton.1 ((mem_clear e).1 (hVS (hSV hy)) j hj)
    exact disjoint_left.1 hS hy (he ▸ hj)
  rcases hSide with hP|hN
  · have hpC := hP ⟨hpW,hpP⟩
    have hsub := hVP.subset_connectedComponentIn ⟨hWV hpW,hpP⟩ (hFree inter_subset_left (disjoint_left.2 fun y hy h=>ne_of_gt hy.2 h))
    exact Or.inl ((connectedComponentIn_eq hpC).symm ▸ hsub)
  · have hnC := hN ⟨hnW,hnN⟩
    have hsub := hVN.subset_connectedComponentIn ⟨hWV hnW,hnN⟩ (hFree inter_subset_left (disjoint_left.2 fun y hy h=>ne_of_lt hy.2 h))
    exact Or.inr ((connectedComponentIn_eq hnC).symm ▸ hsub)

/-- Actual physical lower wedge on a designated adjacent free side.
Its physical path is continuous all the way to the true disk landing;
its lift need only be used at positive height and at the middle endpoint.
The latter is connected to a prescribed small-height stem within the
specified open physical collar neighborhood. -/
theorem actual_cut_free_wedge {T D : Set ℂ} (X : ActualHullExterior T) (hDT : D⊆T)
    (hT : IsClosed T) (hD : IsClosed D) (hFin : (canonicalAngles X.Ψ D).Finite)
    (P : ℂ→↥(Dᶜ)) (hP : IsCoveringMap P)
    (e : LiftIndex P (baseCut X hDT)→(ℂ≃ₜℂ))
    (hLift : ∀ (a : LiftIndex P (baseCut X hDT)) (t : ℝ),P (e a (t:ℂ))=baseCut X hDT a.1 t)
    (hDisj : ∀ a b,a≠b→Disjoint (line e a) (line e b))
    (hUnion : (⋃ a,line e a)=(fun z=>(P z:ℂ)) ⁻¹' (⋃ b : canonicalAngles X.Ψ D,positiveRay X.Ψ b.val))
    (a : LiftIndex P (baseCut X hDT)) {O S F : Set ℂ} (hO : IsOpen O) (hFootO : X.Ψ (0,a.1.val)∈O)
    (hSide : S=positive e a∨S=negative e a)
    (hFS : connectedComponentIn (Clear e {a}) (e a 0)∩S⊆F) {δ : ℝ} (hδ : 0<δ) :
    ∃ b : C(unitInterval,ℂ),LeftProper D b∧b 0=X.Ψ (0,a.1.val)∧(∀ t,b t∈O)∧
      (∀ t : unitInterval,t≠0→b t∉⋃ c : canonicalAngles X.Ψ D,positiveRay X.Ψ c.val)∧
      ∃ w∈F, (P w:ℂ)=b 1∧∃ κ∈Ioo (0:ℝ) δ,
        JoinedIn ((fun z=>(P z:ℂ)) ⁻¹' O) (e a (Real.log κ:ℂ)) w := by
  obtain ⟨χ,hχOpen,hχP,hStem⟩ := actual_strip_lift X hDT hT hD P hP a.1 (e a) (hLift a)
  obtain ⟨η,hη,hη1,hQsub,hLfree,hRfree,hOrient⟩ := actual_strip_side_classification X hDT P e hFin hDisj hUnion a χ hχOpen hχP hStem
  let θ := a.1.val
  have hChoose : ∃ σ : ℝ,(σ=1∨σ=-1)∧∀ x y : ℝ,0<x→0<y→y<η→extendLift χ (x,θ+σ*y)∈S := by
    rcases hOrient with ⟨hLP,hRN⟩|⟨hLN,hRP⟩
    · rcases hSide with h|h
      · refine ⟨-1,Or.inr rfl,fun x y hx hy hyη=>?_⟩
        rw [h]
        exact hLP ⟨(x,θ + (-1)*y),⟨hx,by constructor <;> linarith⟩,rfl⟩
      · refine ⟨1,Or.inl rfl,fun x y hx hy hyη=>?_⟩
        rw [h]
        exact hRN ⟨(x,θ+1*y),⟨hx,by constructor <;> linarith⟩,rfl⟩
    · rcases hSide with h|h
      · refine ⟨1,Or.inl rfl,fun x y hx hy hyη=>?_⟩
        rw [h]
        exact hRP ⟨(x,θ+1*y),⟨hx,by constructor <;> linarith⟩,rfl⟩
      · refine ⟨-1,Or.inr rfl,fun x y hx hy hyη=>?_⟩
        rw [h]
        exact hLN ⟨(x,θ + (-1)*y),⟨hx,by constructor <;> linarith⟩,rfl⟩
  obtain ⟨σ,hσ,hChoose⟩ := hChoose
  have hσAbs : |σ|=1 := hσ.elim (fun h=>by rw [h];norm_num) (fun h=>by rw [h];norm_num)
  let Fabs : ℝ×ℝ→ℂ := fun q=>X.Ψ (|q.1|,q.2)
  have hFabs : Continuous Fabs := X.strip.absolute_height_continuous
  have h0 : (0,θ)∈Fabs ⁻¹' O := by simpa [Fabs,θ] using hFootO
  obtain ⟨ε,hε,hεO⟩ := Metric.isOpen_iff.1 (hO.preimage hFabs) (0,θ) h0
  let κ := min (ε/2) (min (η/2) (δ/2))
  have hκ : 0<κ := lt_min (half_pos hε) (lt_min (half_pos hη) (half_pos hδ))
  have hκε : κ<ε := (min_le_left _ _).trans_lt (by linarith)
  have hκη : κ<η := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hκδ : κ<δ := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hBox (x y : ℝ) (hx : 0≤x) (hxκ : x≤κ) (hy : |y-θ|≤κ) : X.Ψ (x,y)∈O := by
    have hBall : (x,y)∈ball (0,θ) ε := by
      rw [mem_ball,Prod.dist_eq]
      change max (dist x 0) (dist y θ)<ε
      rw [Real.dist_eq,sub_zero,abs_of_nonneg hx,Real.dist_eq]
      exact max_lt (hxκ.trans_lt hκε) (hy.trans_lt hκε)
    have h := hεO hBall
    change X.Ψ (|x|,y)∈O at h
    rwa [abs_of_nonneg hx] at h
  let q : unitInterval→(ℝ×ℝ) := fun t=>(κ*(t:ℝ),θ+σ*(κ*(t:ℝ)))
  have hqC : Continuous q := by fun_prop
  have hq0 (t : unitInterval) : 0≤(q t).1 := mul_nonneg hκ.le t.property.1
  have hq1 (t : unitInterval) : (q t).1≤κ := by dsimp [q];nlinarith [t.property.2,hκ]
  have hq2 (t : unitInterval) : |(q t).2-θ|≤κ := by
    change |θ+σ*(κ*(t:ℝ))-θ|≤κ
    rw [add_sub_cancel_left,abs_mul,hσAbs,one_mul,abs_of_nonneg (hq0 t)]
    exact hq1 t
  have hqPos (t : unitInterval) (ht : t≠0) : 0<(q t).1 := mul_pos hκ (lt_of_le_of_ne t.property.1 (fun h=>ht (Subtype.ext h.symm)))
  let b : C(unitInterval,ℂ) := ⟨fun t=>X.Ψ (q t),
    (hFabs.comp hqC).congr (fun t=>by change X.Ψ (|(q t).1|,(q t).2)=X.Ψ (q t);rw [abs_of_nonneg (hq0 t)])⟩
  have hb0 : b 0=X.Ψ (0,θ) := by change X.Ψ (κ*(0:ℝ),θ+σ*(κ*(0:ℝ)))=_;norm_num
  have hbD : b 0∈D := by rw [hb0];exact (X.strip.boundaryAngles_closed hD).frontier_subset a.1.property.1
  have hbProper : LeftProper D b := ⟨hbD,fun t ht h=>X.strip.out _ _ (hqPos t ht) (hDT h)⟩
  have hbO (t : unitInterval) : b t∈O := hBox _ _ (hq0 t) (hq1 t) (hq2 t)
  have hqAround (t : unitInterval) (ht : t≠0) : q t∈around θ η := by
    have hA := abs_lt.1 ((hq2 t).trans_lt hκη)
    exact ⟨hqPos t ht,by constructor <;> linarith [hA.1,hA.2]⟩
  have hqFree (t : unitInterval) (ht : t≠0) : extendLift χ (q t)∈Free e := by
    have hpos := hqPos t ht
    have hlt := (hq1 t).trans_lt hκη
    rcases hσ with h|h <;> dsimp [q] at * <;> rw [h] at *
    · exact hRfree ⟨(κ*(t:ℝ),θ+1*(κ*(t:ℝ))),⟨hpos,by constructor <;> linarith⟩,rfl⟩
    · exact hLfree ⟨(κ*(t:ℝ),θ+(-1)*(κ*(t:ℝ))),⟨hpos,by constructor <;> linarith⟩,rfl⟩
  have hqP (t : unitInterval) (ht : t≠0) : (P (extendLift χ (q t)):ℂ)=b t := by
    rw [extendLift_eq χ (hqPos t ht)]
    exact congrArg Subtype.val (hχP ⟨q t,hqPos t ht⟩)
  have hbCut (t : unitInterval) (ht : t≠0) : b t∉⋃ c : canonicalAngles X.Ψ D,positiveRay X.Ψ c.val := by
    intro h
    have hp : extendLift χ (q t)∈(fun z=>(P z:ℂ)) ⁻¹' (⋃ b : canonicalAngles X.Ψ D,positiveRay X.Ψ b.val) := by
      change (P (extendLift χ (q t)):ℂ)∈⋃ b : canonicalAngles X.Ψ D,positiveRay X.Ψ b.val
      rw [hqP t ht];exact h
    exact hqFree t ht (hUnion.symm ▸ hp)
  let w := extendLift χ (q 1)
  have hOne : (1:unitInterval)≠0 := by norm_num
  have hwF : w∈F := hFS ⟨hQsub ⟨q 1,hqAround 1 hOne,rfl⟩,hChoose _ _ (hqPos 1 hOne) (hqPos 1 hOne) ((hq1 1).trans_lt hκη)⟩
  have hqP1 : (P w:ℂ)=b 1 := hqP 1 hOne
  let u : unitInterval→(ℝ×ℝ) := fun s=>(κ,θ+σ*(κ*(s:ℝ)))
  have huC : Continuous u := by fun_prop
  have huS (s : unitInterval) : u s∈Strip := hκ
  let L : C(unitInterval,ℂ) := ⟨fun s=>extendLift χ (u s),(extendLift_cont χ).comp_continuous huC huS⟩
  have hL0 : L 0=e a (Real.log κ:ℂ) := by
    change extendLift χ (u 0)=_
    have he : (⟨u 0,huS 0⟩:Strip)=stem θ (Real.log κ) := by
      apply Subtype.ext;apply Prod.ext
      · exact (Real.exp_log hκ).symm
      · simp [u,stem]
    rw [extendLift_eq _ (huS 0),he,hStem]
  have hL1 : L 1=w := by change extendLift χ (u 1)=extendLift χ (q 1);simp [u,q]
  have hLO (s : unitInterval) : (P (L s):ℂ)∈O := by
    change (P (extendLift χ (u s)):ℂ)∈O
    rw [extendLift_eq _ (huS s)]
    have he := congrArg Subtype.val (hχP ⟨u s,huS s⟩)
    change (P (χ ⟨u s,huS s⟩):ℂ)=X.Ψ (u s) at he
    rw [he]
    apply hBox _ _ hκ.le le_rfl
    change |θ+σ*(κ*(s:ℝ))-θ|≤κ
    rw [add_sub_cancel_left,abs_mul,hσAbs,one_mul,abs_of_nonneg (mul_nonneg hκ.le s.property.1)]
    nlinarith [s.property.2,hκ]
  exact ⟨b,hbProper,hb0,hbO,hbCut,w,hwF,hqP1,κ,⟨hκ,hκδ⟩,⟨⟨L,hL0,hL1⟩,hLO⟩⟩

end
end GeneralMultibrot.PrimitiveCanonicalWedge
