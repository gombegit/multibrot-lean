/- Original-plane GR after a genuine last primitive prefix.
Exact disjointness of its finitely many old phase fills permits one
fixed initial chart with target excluding every nonzero old phase.
Then the actual pure-satellite tail is transferred with no new
period-dependent dilatation per step. -/
module
public import GeneralMultibrot.ActualGRArbitraryBaseTower
public import GeneralMultibrot.ActualGRRoundImageTower
public import GeneralMultibrot.ActualPrimitiveMixedBoundaryBridge
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualGRArbitraryBaseTower GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualGRRoundImageTower GeneralMultibrot.ActualGRLocalControlledReturn
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualGRStageZeroAnchors
open GeneralMultibrot.ActualGRStageSemicontinuity GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualSatelliteCopyStage GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualUniformGRTubingQC GeneralMultibrot.ActualUniformGRPrincipal
open GeneralMultibrot.ActualGRThreeStageUniformTubing GeneralMultibrot.ActualGRAllFiniteTypesUniform
namespace GeneralMultibrot.ActualGRArbitraryPrefixGeometry
set_option maxHeartbeats 2200000

/-- Actual primitive-prefix compact phase separation supplies a
genuine old marked return neighborhood disjoint from all other
absolute phases. This premise holds after the last actual primitive
step by ActualPrimitiveMixedBoundaryBridge; it is vacuous for p=1. -/
theorem actual_primitive_prefix_separated_return {d p:ℕ}(hd:2≤d)(hp:0<p){c:ℂ}
    (P:MarkedReturnData d p c)
    (hPrim:∀ (i : ℕ), (i < p) → (0 < i) → Disjoint (littleFill P.L) ((criticalIter d c)^[i] '' littleFill P.L)):
    ∃Q:MarkedReturnData d p c,littleFill Q.L=littleFill P.L∧
      Q.L.V⊆{z|greenPotential d c z<3/4}∧
      ∀ (i : ℕ), (i < p) → (0 < i) → Disjoint Q.L.V ((criticalIter d c)^[i] '' littleFill P.L):=by
  let K:=littleFill P.L
  let f:=criticalIter d c
  let B:Set ℂ:=⋃i:Fin p,if i.val=0 then ∅ else f^[i.val] '' K
  have hK:IsCompact K:=littleFill_isCompact P.L
  have hB:IsCompact B:=by
    change IsCompact (⋃i:Fin p,if i.val=0 then ∅ else f^[i.val] '' K)
    apply isCompact_iUnion
    intro i
    by_cases he:i.val=0
    · simp [he]
    · rw [if_neg he]
      exact hK.image (return_continuous d c i.val)
  let O:Set ℂ:={z|greenPotential d c z<3/4}\B
  have hO:IsOpen O:=(isOpen_lt ((continuous_greenPotential d hd).comp
    (continuous_const.prodMk continuous_id)) continuous_const).sdiff hB.isClosed
  have hKG:K⊆filledJuliaSet d c:=fun z hz=>littleCycle_subset_filled hp P.L
    (mem_littleCycle.2 ⟨0,hp,z,hz,by simp⟩)
  have hKO:K⊆O:=by
    intro z hz
    refine ⟨?_,?_⟩
    · change greenPotential d c z<3/4
      rw [greenPotential_zero_of_mem_filled hd (hKG hz)]
      norm_num
    · intro hzB
      obtain ⟨i,hi⟩:=mem_iUnion.1 hzB
      by_cases he:i.val=0
      · simpa [he] using hi
      · rw [if_neg he] at hi
        exact disjoint_left.1 (hPrim i.val i.isLt (Nat.pos_of_ne_zero he)) hz hi
  obtain ⟨Q,hQ,_,hQV⟩:=actual_little_return_shrink_into_open hd hp P hO hKO
  have hSub:Q.L.V⊆O:=subset_closure.trans hQV
  refine ⟨Q,hQ,hSub.trans sdiff_subset,?_⟩
  intro i hi hi0
  refine disjoint_left.2 (fun z hz hz' => (hSub hz).2 ?_)
  exact mem_iUnion.2 ⟨⟨i,hi⟩,by simpa [hi0.ne'] using hz'⟩

variable {d p:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}

def sourceZero (T:PhysicalTower d hd E c e p)(k:ℕ):Set ℂ:=stageZeroSurvivor (T.stage k).S c

def sourceFlower (T:PhysicalTower d hd E c e p)(k i:ℕ):Set ℂ:=
  ⋃j∈Finset.range (T.q k),(criticalIter d c)^[towerPeriod p T.q k*j+i] '' sourceZero T k

def sourceReservoir (T:PhysicalTower d hd E c e p)(k:ℕ):Set ℂ:=
  {z|greenPotential d c z<1}\⋃i∈Finset.range (towerPeriod p T.q k),sourceFlower T k i

lemma sourceZero_inside_prefix (hE:∀c,E.chart c=parameterPhi d hd c)
    (T:PhysicalTower d hd E c e p)(P:MarkedReturnData d p c)
    (hInit:sourceZero T 0⊆littleFill P.L)(k:ℕ):
    sourceZero T k⊆littleFill P.L:=
  ((actual_arbitrary_base_zero_nested hE T) (Nat.zero_le k)).trans hInit

/-- Exact physical residue decomposition inside the genuine prefix
phase. This is forward-invariance, not a heuristic membership test. -/
theorem sourceFlower_prefix_residue (hE:∀c,E.chart c=parameterPhi d hd c)
    (T:PhysicalTower d hd E c e p)(P:MarkedReturnData d p c)
    (hInit:sourceZero T 0⊆littleFill P.L)(k i:ℕ):
    sourceFlower T k i⊆(criticalIter d c)^[i%p] '' littleFill P.L:=by
  let f:=criticalIter d c
  let F:=f^[p]
  let K:=littleFill P.L
  have hInv:MapsTo F K K:=fun _ hz=>littleFill_return_invariant P.L hz
  have hSub:=sourceZero_inside_prefix hE T P hInit k
  intro z hz
  obtain ⟨j,hj,w,hw,rfl⟩:=mem_iUnion₂.1 hz
  let m:=towerPeriod 1 T.q k*j+i/p
  have he:towerPeriod p T.q k*j+i=i%p+p*m:=by
    dsimp[m]
    rw [←towerPeriod_factor p T.q k,mul_add,←mul_assoc]
    have hi:=Nat.mod_add_div i p
    omega
  refine ⟨F^[m] w,(hInv.iterate m) (hSub hw),?_⟩
  change f^[i%p] (F^[m] w)=f^[towerPeriod p T.q k*j+i] w
  rw [←iterate_mul,←iterate_add_apply,←he]

/-- Under the single true prefix return conjugacy, every phase
whose index is a multiple of the absolute prefix period is EXACTLY
the corresponding intrinsic actual model flower. -/
theorem sourceFlower_exact_model_image {b:ℕ}
    (hE:∀c,E.chart c=parameterPhi d hd c)
    (T:PhysicalTower d hd E c e p)(P:MarkedReturnData d p c)
    (hInit:sourceZero T 0⊆littleFill P.L)
    {a:ℂ}(J:ℂ≃ₜℂ)(hConj:∀z∈P.L.U,J ((criticalIter d c)^[p] z)=criticalIter d a (J z))
    (T':BoundedTower hd E a b)(hQ:T'.relative=T.q)(hP:T'.period=towerPeriod 1 T.q)
    (hK:∀i,T'.zero i=J '' sourceZero T i)(k i:ℕ):
    J '' sourceFlower T k (p*i)=T'.flower k i:=by
  let f:=criticalIter d c
  let F:=f^[p]
  let g:=criticalIter d a
  let K:=littleFill P.L
  have hInv:MapsTo F K K:=fun _ hz=>littleFill_return_invariant P.L hz
  have hSub:=sourceZero_inside_prefix hE T P hInit k
  have hIt(w:ℂ)(hw:w∈sourceZero T k)(j:ℕ):J (F^[j] w)=g^[j] (J w):=by
    induction j with
    |zero=>rfl
    |succ j ih=>rw [iterate_succ_apply',iterate_succ_apply',hConj _ (littleFill_subset_U P.L ((hInv.iterate j) (hSub hw))),ih]
  have hP':p*T'.period k=towerPeriod p T.q k:=by rw[hP];exact towerPeriod_factor p T.q k
  have hQ':T'.relative k=T.q k:=congrFun hQ k
  ext z;constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨j,hj,w,hwK,hwEq⟩:=mem_iUnion₂.1 hv
    have he:towerPeriod p T.q k*j+p*i=p*(T'.period k*j+i):=by rw [←hP'];ring
    rw [←hwEq,he,iterate_mul,hIt w hwK]
    exact mem_iUnion₂.2 ⟨j,by rwa[hQ'],J w,by rw[hK];exact mem_image_of_mem J hwK,rfl⟩
  · intro hz
    obtain ⟨j,hj,v,hv,hvz⟩:=mem_iUnion₂.1 hz
    rw [hK] at hv
    obtain ⟨w,hw,rfl⟩:=hv
    have he:towerPeriod p T.q k*j+p*i=p*(T'.period k*j+i):=by rw [←hP'];ring
    refine ⟨f^[towerPeriod p T.q k*j+p*i] w,mem_iUnion₂.2 ⟨j,by rwa[←hQ'],w,hw,rfl⟩,?_⟩
    rw [he,iterate_mul,hIt w hw]
    exact hvz

/-- A source collar excludes precisely all original nonzero old
phase residues once the actual primitive prefix was separated. -/
theorem sourceFlower_nonzero_residue_excluded
    (hE:∀c,E.chart c=parameterPhi d hd c)
    (T:PhysicalTower d hd E c e p)(P:MarkedReturnData d p c)(hp:0<p)
    (hInit:sourceZero T 0⊆littleFill P.L)
    {U:Set ℂ}(hSep:∀ (i : ℕ), (i < p) → (0 < i) → Disjoint U ((criticalIter d c)^[i] '' littleFill P.L))
    (k i:ℕ)(hi:i%p≠0):Disjoint U (sourceFlower T k i):=
  (hSep (i%p) (Nat.mod_lt _ hp) (Nat.pos_of_ne_zero hi)).mono_right
    (sourceFlower_prefix_residue hE T P hInit k i)

end GeneralMultibrot.ActualGRArbitraryPrefixGeometry
