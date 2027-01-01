/- Exact full relative path-class reflection by a true iterate.
The entire target homotopy in the positive complement lifts
through the polynomial covering on the preimage of that
complement. The preimage misses the full positive orbit.
A matching source representative is therefore enough; no
injectivity of f^P or ad hoc inverse branch assumed. -/
module
public import GeneralMultibrot.ActualB13LandedPathClassOperations
public import GeneralMultibrot.ActualB13SameDiskCapClass
public import GeneralMultibrot.ActualB13PostcriticalAvoidanceCore
public import GeneralMultibrot.PolynomialCovering
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric
open GeneralMultibrot GeneralMultibrot.PolynomialCovering GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1
set_option maxHeartbeats 3500000

/-- Every critical value of the true iterate belongs to the
positive critical orbit; this includes the full finite set. -/
theorem actual_iterate_critical_value_subset_positive (d:ℕ)(c:ℂ)(P:ℕ):
    criticalValueSet d c P⊆positivePostcritical d c:=by
  rintro z ⟨j,hj,rfl⟩
  refine ⟨j-1,?_⟩
  change (criticalIter d c)^[j-1+1] 0=criticalOrbit d c j
  rw [Nat.sub_add_cancel (mem_Icc.mp hj).1] <;> rfl

theorem actual_iterate_preimage_positive_complement {d:ℕ}{c:ℂ}(P:ℕ):
    ((criticalIter d c)^[P])⁻¹' (positivePostcritical d c)ᶜ⊆(positivePostcritical d c)ᶜ:=by
  intro z hz hP
  obtain ⟨j,rfl⟩:=hP
  apply hz
  refine ⟨P+j,?_⟩
  change criticalOrbit d c (P+j+1)=(criticalIter d c)^[P] (criticalOrbit d c (j+1))
  simp only[criticalOrbit,←iterate_add_apply]
  rfl

theorem actual_cover_reflects_full_landed_class
    {X Y:Set ℂ}{F:ℂ→ℂ}(hF:IsCoveringMapOn F Y)(hXY:X=F⁻¹'Y)
    {a b b':ℂ}{g h:ℝ→ℂ}(G:FullPath X a b g)(H:FullPath X a b' h)
    (hClass:Lnd Y (F∘g) (F∘h)):
    Lnd X g h:=by
  subst X
  let X:=F⁻¹'Y
  let f:X→Y:=fun z=>⟨F z,z.2⟩
  have cov:IsCoveringMap f:=hF.isCoveringMap_restrictPreimage
  let I:=I₁
  letI:ContractibleSpace I:=(convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,zI⟩
  letI:LocallyPathConnectedSpace I:=(convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  let z0:I:=⟨0,zI⟩
  let z1:I:=⟨1,oI⟩
  let g':I→X:=fun t=>⟨g t,G.2.1 t.2⟩
  let h':I→X:=fun t=>⟨h t,H.2.1 t.2⟩
  have hgc:Continuous g':=(continuousOn_iff_continuous_domRestrict.mp G.1).subtype_mk _
  have hhc:Continuous h':=(continuousOn_iff_continuous_domRestrict.mp H.1).subtype_mk _
  have hEnd:(F∘g) 1∈Y:=G.2.1 oI
  obtain ⟨B,hBc,hBm,hBe,hBs⟩:=hClass.full_square hEnd
  let B':C(I×I,Y):=⟨fun z=>⟨B (z.1.val,z.2.val),hBm ⟨z.1.2,z.2.2⟩⟩,
    (hBc.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))
      (fun z=>⟨z.1.2,z.2.2⟩)).subtype_mk _⟩
  have hInit:f (g' z0)=B' (z0,z0):=Subtype.ext ((hBe 0 zI).1.symm)
  obtain ⟨L,⟨hL0,hL⟩,_⟩:=cov.existsUnique_continuousMap_lifts B' (z0,z0) (g' z0) hInit
  have hLInit:(fun t:I=>L (z0,t))=g':=cov.eq_of_comp_eq
    (L.continuous.comp (continuous_const.prodMk continuous_id)) hgc
    (funext fun t=>by
      apply Subtype.ext
      exact (congrArg Subtype.val (congrFun hL (z0,t))).trans ((hBe t.val t.2).1)) z0 hL0
  have hLLeft:(fun s:I=>L (s,z0))=(fun _=>g' z0):=cov.eq_of_comp_eq
    (L.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
    (funext fun s=>by
      apply Subtype.ext
      exact (congrArg Subtype.val (congrFun hL (s,z0))).trans ((hBs s.val s.2).1)) z0 hL0
  have hStart:g' z0=h' z0:=Subtype.ext (G.2.2.1.trans H.2.2.1.symm)
  have hLFinal:(fun t:I=>L (z1,t))=h':=cov.eq_of_comp_eq
    (L.continuous.comp (continuous_const.prodMk continuous_id)) hhc
    (funext fun t=>by
      apply Subtype.ext
      exact (congrArg Subtype.val (congrFun hL (z1,t))).trans ((hBe t.val t.2).2))
    z0 ((congrFun hLLeft z1).trans hStart)
  have hLRight:(fun s:I=>L (s,z1))=(fun _=>g' z1):=cov.eq_of_comp_eq
    (L.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
    (funext fun s=>by
      apply Subtype.ext
      exact (congrArg Subtype.val (congrFun hL (s,z1))).trans ((hBs s.val s.2).2))
    z0 (congrFun hLInit z1)
  classical
  let S:ℝ×ℝ→ℂ:=fun z=>if hz:z∈I×ˢI then (L (⟨z.1,hz.1⟩,⟨z.2,hz.2⟩):ℂ) else a
  have hS(z:ℝ×ℝ)(hz:z∈I×ˢI):S z=L (⟨z.1,hz.1⟩,⟨z.2,hz.2⟩):=dif_pos hz
  have hSc:ContinuousOn S (I×ˢI):=by
    rw[continuousOn_iff_continuous_domRestrict]
    have hι:Continuous (fun z:↥(I×ˢI)=>((⟨z.val.1,z.2.1⟩:I),(⟨z.val.2,z.2.2⟩:I))):=
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    exact (continuous_subtype_val.comp (L.continuous.comp hι)).congr fun z=>(hS z z.2).symm
  refine ⟨S,hSc,?_,?_,?_⟩
  · intro z hz
    rw[hS z ⟨hz.1,landed_sub hz.2⟩]
    exact (L _).2
  · intro t ht
    rw[hS (0,t) ⟨zI,ht⟩,hS (1,t) ⟨oI,ht⟩]
    exact ⟨congrArg Subtype.val (congrFun hLInit ⟨t,ht⟩),
      congrArg Subtype.val (congrFun hLFinal ⟨t,ht⟩)⟩
  · intro s hs
    rw[hS (s,0) ⟨hs,zI⟩,hS (s,1) ⟨hs,oI⟩]
    exact ⟨congrArg Subtype.val (congrFun hLLeft ⟨s,hs⟩),
      congrArg Subtype.val (congrFun hLRight ⟨s,hs⟩)⟩

theorem actual_iterate_reflects_full_positive_class {d P:ℕ}(hd:2≤d){c a b b':ℂ}
    {g h:ℝ→ℂ}
    (G:FullPath (((criticalIter d c)^[P])⁻¹' (positivePostcritical d c)ᶜ) a b g)
    (H:FullPath (((criticalIter d c)^[P])⁻¹' (positivePostcritical d c)ᶜ) a b' h)
    (hClass:Lnd (positivePostcritical d c)ᶜ
      (((criticalIter d c)^[P])∘g) (((criticalIter d c)^[P])∘h)):
    Lnd (positivePostcritical d c)ᶜ g h:=by
  have hCov: IsCoveringMapOn (criticalIter d c)^[P] (positivePostcritical d c)ᶜ:=
    (iterate_isCoveringMapOn hd c P).mono
      (compl_subset_compl.2 (actual_iterate_critical_value_subset_positive d c P))
  exact (actual_cover_reflects_full_landed_class hCov rfl G H hClass).mono
    (actual_iterate_preimage_positive_complement P)

end GeneralMultibrot.ActualNormalizedFilledEnd
