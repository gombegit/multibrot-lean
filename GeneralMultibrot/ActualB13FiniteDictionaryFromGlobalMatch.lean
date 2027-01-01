/- Construct the actual finite model-to-original dictionary from
complete global ray matching in the one chosen hybrid chart.
Index by the ACTUAL target ray/landing pairs, and choose their
genuine original antecedents. Limit uniqueness gives injectivity;
no unjustified global original-phase bijection is needed. The
complete model ray family is retained literally. -/
module
public import GeneralMultibrot.ActualB13TrueFiniteRelativePuzzleTransfer
public import GeneralMultibrot.ActualALHybridCompleteMarks
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualALHybridCompleteMarks
open GeneralMultibrot.ActualPairedSatelliteState GeneralMultibrot.ActualCommonMarkedInversePhaseSets
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.LittleReturnGeometry
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 2900000

theorem actual_global_mark_match_iUnion {d:ℕ}(hd:2≤d){a b:ℂ}{J:ℂ→ℂ}
    {ι:Type*}(K L:ι→Set ℂ)(h:∀i,TrueGlobalMarkMatch hd a b J (K i) (L i)):
    TrueGlobalMarkMatch hd a b J (⋃i,K i) (⋃i,L i):=by
  constructor
  · intro u hu
    obtain ⟨i,hi⟩:=mem_iUnion.1 hu.2.1
    obtain ⟨v,hv,he,hLim⟩:=(h i).1 u ⟨hu.1,hi,hu.2.2⟩
    exact ⟨v,⟨hv.1,mem_iUnion.2 ⟨i,hv.2.1⟩,hv.2.2⟩,he,hLim⟩
  · intro v hv
    obtain ⟨i,hi⟩:=mem_iUnion.1 hv.2.1
    obtain ⟨u,hu,he,hLim⟩:=(h i).2 v ⟨hv.1,hi,hv.2.2⟩
    exact ⟨u,⟨hu.1,mem_iUnion.2 ⟨i,hu.2.1⟩,hu.2.2⟩,he,hLim⟩

theorem actual_finite_relative_dictionary_of_global_match {d n:ℕ}{hd:2≤d}{a:ℂ}
    (T:TrackedReturn d hd a n)(Ca:ModelChart T){K L:Set ℂ}
    (hK:K⊆littleFill T.L)
    (h:TrueGlobalMarkMatch hd a Ca.a Ca.J K L)
    (hTwo:∀u∈actualRayLandingPairs hd Ca.a L,∃v∈actualRayLandingPairs hd Ca.a L,
      u.1≠v.1∧u.2=v.2):
    ∃M:TrueFiniteRelativeMarks T Ca (actualRayLandingPairs hd Ca.a L),
      (∀i,M.za i∈K)∧
      (∀i,M.qa i=i.val.1)∧
      range M.qa=Prod.fst '' actualRayLandingPairs hd Ca.a L∧
      range M.phase⊆Prod.fst '' actualRayLandingPairs hd a K:=by
  classical
  let X:=actualRayLandingPairs hd Ca.a L
  have hChoose(i:X):∃u∈actualRayLandingPairs hd a K,i.val.2=Ca.J u.2∧
      Tendsto (fun t=>globalPhi d hd Ca.a (Ca.J
        (rayPt (fun p=>globalChi d hd p.1 p.2) a u.1 t))) (𝓝[>]0) (𝓝 i.val.1):=
    h.2 i.val i.2
  choose u hu huEq huLim using hChoose
  have hSub:littleFill T.L⊆T.L.V:= (littleFill_subset_U _).trans (subset_closure.trans T.L.closureIn)
  have hQa:Injective (fun i:X=>i.val.1):=by
    intro i j he
    change i.val.1=j.val.1 at he
    have hi:=i.2.2.2
    rw[he] at hi
    have hJ:i.val.2=j.val.2:=tendsto_nhds_unique hi j.2.2.2
    exact Subtype.ext (Prod.ext he hJ)
  have hPhase:Injective (fun i:X=>(u i).1):=by
    intro i j he
    apply hQa
    change (u i).1=(u j).1 at he
    have hi:=huLim i
    rw[he] at hi
    exact tendsto_nhds_unique hi (huLim j)
  have hMem(i:X):(u i).2∈littleFill T.L:=hK (hu i).2.1
  have hTwo':∀i:X,∃j:X,j≠i∧(u j).2=(u i).2:=by
    intro i
    obtain ⟨v,hv,hNe,hEq⟩:=hTwo i.val i.2
    let j:X:=⟨v,hv⟩
    refine ⟨j,fun he=>hNe (congrArg (fun i:X=>i.val.1) he.symm),?_⟩
    apply Ca.Ji (hSub (hMem j)) (hSub (hMem i))
    rw[←huEq,←huEq]
    exact hEq.symm
  let M:TrueFiniteRelativeMarks T Ca X:=
    {phase:=fun i=>(u i).1
     za:=fun i=>(u i).2
     qa:=fun i=>i.val.1
     unit:=fun i=>(hu i).1
     qaUnit:=fun i=>i.2.1
     phaseInj:=hPhase
     qaInj:=hQa
     zaK:=hMem
     zaLand:=fun i=>(hu i).2.2
     qaLand:=fun i=>huEq i ▸ i.2.2.2
     qaLim:=huLim
     two:=hTwo'}
  refine ⟨M,fun i=>(hu i).2.1,fun _=>rfl,?_,?_⟩
  · ext q
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i.val,i.2,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨⟨i,hi⟩,rfl⟩
  · rintro q ⟨i,rfl⟩
    exact ⟨u i,hu i,rfl⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
