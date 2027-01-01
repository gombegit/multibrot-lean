/-
Private general-degree Multibrot. Construct the bona fide finite
paired-ray system directly from every true landed global ray at
the specified finite physical cusp set. The only geometry input
is genuine two-sided material for one companion ray pair per
true ray, not assumed circle labels. Actual access theory
supplies both distinct ordinary phases and their exact limits.
The resulting mark circle is exactly the set of ALL true ray
marks, with no additional symbolic or unmarked phases.
-/
module
public import GeneralMultibrot.CanonicalActualFinitePairedCutSystem

@[expose] public section
open Set Filter Topology Metric Function Complex
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.PrimitiveHullInversion
open GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualDynamicalBoettcher

/-- Every real actual landed ray with a genuine occupied companion
pair supplies a bona fide pair record. The ordinary phases are
obtained from the physical marking theorem, not chosen a priori. -/
theorem actual_make_paired_cut {d:ℕ} (hd:2≤d) {c p:ℂ} (hc:c∈multibrotSet d)
    {A B:ℝ} (hAB:A<B) (hB1:B<A+1)
    (ha:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 p))
    (hb:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 p))
    {K:Set ℂ} {φ θ:ℂ→ℂ} (E:ExteriorPair K φ θ) (hK:IsCompact K)
    (hKF:K⊆filledJuliaSet d c) (hp:p∈K)
    (hKU:(K∩connectedComponentIn (actualClosedRay hd c A p∪actualClosedRay hd c B p)ᶜ
      (physicalStrip hd c (1,(A+B)/2))).Nonempty)
    (hKV:(K∩connectedComponentIn (actualClosedRay hd c A p∪actualClosedRay hd c B p)ᶜ
      (physicalStrip hd c (1,(B+A+1)/2))).Nonempty) :
    ∃ M:ActualOrdinaryPairedCut hd c K θ,M.A=A∧M.B=B∧M.p=p := by
  obtain ⟨q₁,q₂,_,_,h1,h2,hneq,hL₁,hL₂,_,_,_,_,_,_,_⟩ :=
    actual_finer_ray_marking_full hd hc hAB hB1 ha hb E hK hKF hp hKU hKV
  exact ⟨⟨A,B,p,hAB,hB1,hp,ha,hb,hKU,hKV,q₁,q₂,h1,h2,hneq,hL₁,hL₂⟩,rfl,rfl,rfl⟩

/-- Exact physical global ray to completed pair-arm limit
conversion, for arbitrary ordinary exterior conformal maps. -/
theorem actual_pair_arm_ordinary_limit {d:ℕ} (hd:2≤d) {c p:ℂ} {A:ℝ}
    {θ:ℂ→ℂ} {q:ℂ}
    (hL:Tendsto (θ∘completedRay hd c A p) (𝓝[>] 0) (𝓝 q)) :
    Tendsto (θ∘rayPt (fun (v:ℂ × ℂ)=>globalChi d hd v.1 v.2) c (stripExp (0,A)))
      (𝓝[>] 0) (𝓝 q) := by
  refine hL.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [Function.comp_def,completedRay,extendLanding,show 0<t from ht,physicalStrip_as_ray]

/-- Construct a complete finite actual cusp pair system, given
true two-sided material for some actual companion pair at each
true physical old-ray mark. The original finite list is all
physical landed rays; an auxiliary chosen pair does not create
any new ordinary phases. -/
theorem actual_construct_complete_paired_system {d:ℕ} (hd:2≤d) {c:ℂ}
    (hc:c∈multibrotSet d) {K M:Set ℂ} {φ θ P:ℂ→ℂ} {h:ℝ}
    (E:ExteriorPair K φ θ) (hK:IsCompact K) (hKF:K⊆filledJuliaSet d c)
    (hMK:M⊆K) (R:ReflectedOrdinaryEnd θ P h)
    (hRay:(actualRayLandingPairs hd c M).Finite)
    (hRayNonempty:(actualRayLandingPairs hd c M).Nonempty)
    (hComp:∀ v∈actualRayLandingPairs hd c M,∃ A B:ℝ,
      A<B∧B<A+1∧(v.1=stripExp (0,A)∨v.1=stripExp (0,B))∧
      Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 v.2)∧
      Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 v.2)∧
      (K∩connectedComponentIn (actualClosedRay hd c A v.2∪actualClosedRay hd c B v.2)ᶜ
        (physicalStrip hd c (1,(A+B)/2))).Nonempty∧
      (K∩connectedComponentIn (actualClosedRay hd c A v.2∪actualClosedRay hd c B v.2)ᶜ
        (physicalStrip hd c (1,(B+A+1)/2))).Nonempty) :
    ∃ C:Set ℂ,C.Finite∧C.Nonempty∧(∀ q∈C,‖q‖=1)∧
      (∀ x:ℝ,x∈actualRealRayMarks hd c M R↔R.axisPhase x∈C)∧
      ∃ S₀:ActualPairedCutSystem hd c K θ C,∀ j:Fin S₀.m,(S₀.pair j).p∈M := by
  classical
  let L:=actualRayLandingPairs hd c M
  letI : Finite L:=hRay
  letI : Nonempty L:=hRayNonempty.coe_sort
  let m:=Nat.card L
  let e:Fin m≃L:=(Nat.equivFinOfCardPos (Nat.card_pos (α:=L)).ne').symm
  have hPair (j:Fin m):∃ v:ActualOrdinaryPairedCut hd c K θ,
      v.p=(e j).1.2∧((e j).1.1=stripExp (0,v.A)∨(e j).1.1=stripExp (0,v.B)) := by
    obtain ⟨A,B,hAB,hB1,hAngle,ha,hb,hU,hV⟩:=hComp (e j).1 (e j).2
    obtain ⟨v,hA,hB,hp⟩:=actual_make_paired_cut hd hc hAB hB1 ha hb E hK hKF (hMK (e j).2.2.1) hU hV
    exact ⟨v,hp,by rw [hA,hB];exact hAngle⟩
  choose v hp hAngle using hPair
  let C:Set ℂ:=range (fun j=> (v j).qA)∪range (fun j=>(v j).qB)
  have hC:C.Finite:=(finite_range _).union (finite_range _)
  have hCN:C.Nonempty:=⟨(v (e.symm (Classical.choice inferInstance))).qA,Or.inl (mem_range_self _)⟩
  let S₀:ActualPairedCutSystem hd c K θ C:=⟨m,v,fun q=>by
    constructor
    · rintro (⟨j,rfl⟩|⟨j,rfl⟩)
      · exact ⟨j,Or.inl rfl⟩
      · exact ⟨j,Or.inr rfl⟩
    · rintro ⟨j,h|h⟩
      · exact Or.inl ⟨j,h.symm⟩
      · exact Or.inr ⟨j,h.symm⟩⟩
  have hM (j:Fin m):(v j).p∈M:=(hp j).symm ▸ (e j).2.2.1
  refine ⟨C,hC,hCN,?_,?_,S₀,hM⟩
  · rintro _ (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact (v j).qAN
    · exact (v j).qBN
  · intro x;constructor
    · rintro ⟨u,p,hu,hp',hLand,hL⟩
      let i:L:=⟨(u,p),hu,hp',hLand⟩
      let j:=e.symm i
      have hj:e j=i:=e.apply_symm_apply i
      have hA:=hAngle j
      rw [hj] at hA
      change u=stripExp (0,(v j).A)∨u=stripExp (0,(v j).B) at hA
      rcases hA with he|he
      · rw [he] at hL
        have hh:=tendsto_nhds_unique hL (actual_pair_arm_ordinary_limit hd (v j).limitA)
        exact Or.inl ⟨j,hh.symm⟩
      · rw [he] at hL
        have hh:=tendsto_nhds_unique hL (actual_pair_arm_ordinary_limit hd (v j).limitB)
        exact Or.inr ⟨j,hh.symm⟩
    · rintro (⟨j,hj⟩|⟨j,hj⟩)
      · refine ⟨stripExp (0,(v j).A),(v j).p,by rw [stripExp_norm];simp,hM j,?_,?_⟩
        · simpa only [physicalStrip_as_ray] using (v j).landA
        · exact hj ▸ actual_pair_arm_ordinary_limit hd (v j).limitA
      · refine ⟨stripExp (0,(v j).B),(v j).p,by rw [stripExp_norm];simp,hM j,?_,?_⟩
        · simpa only [physicalStrip_as_ray] using (v j).landB
        · exact hj ▸ actual_pair_arm_ordinary_limit hd (v j).limitB

end GeneralMultibrot.CanonicalFullContinuum
