/- Reconstructed from intact actual physical stage tower. Earlier version
was verified before rollback; this regenerated source is pending kernel check. -/
module
public import GeneralMultibrot.ActualALRelativeFlowerFull
public import GeneralMultibrot.ActualALStageSiblingExclusion
public import GeneralMultibrot.ActualPhaseAFinePeriodicDegree
public import GeneralMultibrot.ActualPeriodicPhysicalFullTower
public import GeneralMultibrot.ActualALStageBushDynamics

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ParameterRaysCore
open GeneralMultibrot.ActualGRArbitraryPrefixGeometry GeneralMultibrot.ActualGRArbitraryBaseTower
open GeneralMultibrot.ActualGRLocalReturnShrink GeneralMultibrot.ActualGRStageSemicontinuity
open GeneralMultibrot.ActualGRPrefixPhaseAAlignment GeneralMultibrot.ActualSatelliteCopyStage
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAFinePeriodicDegree
open GeneralMultibrot.ActualALRelativeFlowerFull GeneralMultibrot.ActualALStageSiblingExclusion
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualRelativeMarkedChildGeometry
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualFineIslandComponentChain GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ActualALStageBushDynamics
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRawPhaseCapture GeneralMultibrot.PolynomialCovering
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3000000

structure StageCyclicData {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
    (T:PhysicalTower d hd E c e base)(j:ℕ) where
  R:MarkedReturnData d (towerPeriod base T.q (j+1)*T.q (j+1)) c
  fill:littleFill R.L=sourceZero T (j+1)
  y:ℂ
  per:ExactPeriodicPoint d c y (towerPeriod base T.q (j+1))
  anchor:∀i:Fin (towerPeriod base T.q (j+1)),(criticalIter d c)^[i.val] y∈actualFlower R.L i
  global:∀i,actualFlower R.L i⊆filledJuliaSet d c
  compact:∀i,IsCompact (actualFlower R.L i)
  conn:∀i,IsPreconnected (actualFlower R.L i)
  full:∀i,IsPreconnected (actualFlower R.L i)ᶜ
  nontrivial:∀i,(actualFlower R.L i).Nontrivial
  disjoint:∀i j,i≠j→Disjoint (actualFlower R.L i) (actualFlower R.L j)
  maps:∀i,MapsTo (criticalIter d c) (actualFlower R.L i) (actualFlower R.L (finRotate _ i))
  center:Fin (towerPeriod base T.q (j+1))
  centerLast:center.val+1=towerPeriod base T.q (j+1)
  centerEq:actualFlower R.L center=sourceFlower T (j+1) 0
  centerZero:(0:ℂ)∈actualFlower R.L center
  whole:(⋃i,actualFlower R.L i)=⋃i∈Finset.range (towerPeriod base T.q (j+1)),sourceFlower T (j+1) i
  cv:∃i,c∈actualFlower R.L i

variable {d base:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
  {T:PhysicalTower d hd E c e base}{j:ℕ}

def StageCyclicData.Y (G:StageCyclicData T j)(V:Set ℂ)(k:ℕ):Set ℂ:=
  depthDomain d c (actualFlower G.R.L) V (towerPeriod base T.q (j+1)*k)

def StageCyclicData.K (G:StageCyclicData T j)(k:ℕ):Set ℂ:=
  depthFlower d c (finRotate _) (actualFlower G.R.L) (fun i=>(criticalIter d c)^[i.val] G.y)
    (towerPeriod base T.q (j+1)*k) G.center

theorem actual_AL_stage_cyclic_data (T:PhysicalTower d hd E c e base)
    (hE:∀c,E.chart c=parameterPhi d hd c)(hc:c∈RepellingInfinite d)(j:ℕ):
    Nonempty (StageCyclicData T j):=by
  let p:=towerPeriod base T.q (j+1)
  let q:=T.q (j+1)
  let f:=criticalIter d c
  let S₀:=(T.stage j).S
  let S₁:=(T.stage (j+1)).S
  obtain ⟨L₀,hU₀,hVc₀,hVb₀,hVf₀,hSkip₀,h0₀,hL₀⟩:=
    actual_stage_zero_survivor_is_littleFill hd E hE S₀ S₀.aInCopy S₀.a_ne_root
  obtain ⟨y,hy,hyR,hyA,hyB,_,L,hU,hVc',hVb',hVf,hSkip,h0,hyK,_,_,_,hEq,_,_⟩:=
    S₁.phase hE S₁.aInCopy S₁.a_ne_root
  have he₀:sourceZero T j=littleFill L₀:=hL₀
  have he:sourceZero T (j+1)=littleFill L:=by
    change stageZeroSurvivor S₁ c=littleFill L
    unfold stageZeroSurvivor stageValueSurvivor
    rw [←hEq]
    exact actual_first_phase_fill_full_preimage hd S₁.pos L hU h0
  have hSub:littleFill L⊆littleFill L₀:=by
    rw [←he₀,←he]
    exact (actual_arbitrary_base_zero_nested hE T) (by omega)
  let O:ReturnGeom L₀:=⟨hU₀,hVc₀,hVb₀,hVf₀,hSkip₀,h0₀⟩
  let G:ReturnGeom L:=⟨hU,hVc',hVb',hVf,hSkip,h0⟩
  let R:MarkedReturnData d (p*q) c:=⟨L,hU,hVc',hVb',hVf,hSkip,h0⟩
  let B:=actualFlower L
  let b:=fun i:Fin p=>f^[i.val] y
  have hp:0<p:=hy.1
  have hq':2≤q:=S₁.q_ge
  have hpq:0<p*q:=Nat.mul_pos hp (by omega)
  have hGeo(i:Fin p):=actual_relative_marked_children_geometry hd hq' i.isLt hc hy L₀ L
    O.Ueq O.Vconn O.Vbounded O.zero G.Ueq G.Vconn G.Vbounded G.Vfull G.skip G.zero hSub hyK hyA S₁.AP S₁.AM
  have hBgeom(i:Fin p):=actual_relative_flower_full hd hq' hc hy L₀ L O G hSub hyK hyA S₁.AP S₁.AM i
  have hbi(i:Fin p):b i∈B i:=by
    let a:Fin q:=⟨0,by omega⟩
    exact mem_iUnion.2 ⟨a,((hGeo i).1 a).2.1⟩
  have hBglob(i:Fin p):B i⊆filledJuliaSet d c:=by
    have hLglob:littleFill L⊆filledJuliaSet d c:=fun z hz=>
      littleCycle_subset_filled hpq L (mem_littleCycle.2 ⟨0,hpq,z,hz,by simp⟩)
    have hFglob:MapsTo f (filledJuliaSet d c) (filledJuliaSet d c):=by
      intro z hz
      have hh:z∈f⁻¹'filledJuliaSet d c:=by
        change z∈criticalIter d c⁻¹'filledJuliaSet d c
        rw [preimage_filledJuliaSet hd];exact hz
      exact hh
    intro z hz
    obtain ⟨a,w,hw,rfl⟩:=mem_iUnion.1 hz
    exact (hFglob.iterate _) (hLglob hw)
  have hBMap:∀i:Fin p,MapsTo f (B i) (B (finRotate p i)):=actual_flower_forward_rotate L
  have hCycle:=actual_finRotate_full_cycle hp
  obtain ⟨⟨i₀,hi₀,hB₀⟩,_⟩:=actual_prefix_PhaseA_reservoir_alignment hd T (j+1) R he.symm
  change B i₀=sourceFlower T (j+1) 0 at hB₀
  have hBinit:B i₀⊆sourceZero T j:=by
    rw [hB₀]
    exact (actual_AL_stage_other_bouquets_compact T hE j).1
  have hBd:∀i i':Fin p,i≠i'→Disjoint (B i) (B i'):=by
    intro i i' hne
    obtain ⟨r,hr,_⟩:=hCycle i i₀
    let i'':Fin p:=((finRotate p:Fin p→Fin p)^[r.val]) i'
    have hne':i''≠i₀:=by
      intro he'
      exact hne ((finRotate p).injective.iterate r.val (hr.trans he'.symm))
    have hlt:i''.val+1<p:=by
      have hh:=i''.isLt
      by_contra! h
      exact hne' (Fin.ext (by omega))
    have hMod:(i''.val+1)%p≠0:=by rw [Nat.mod_eq_of_lt hlt];omega
    have hDis:=actual_older_stage_excludes_deeper_flower T hE (j:=j) (k:=j+1) (i:=i''.val+1) le_rfl hMod
    have hB'':B i''=sourceFlower T (j+1) (i''.val+1):=actual_prefix_PhaseA_flower_eq T (j+1) L he.symm i''
    apply disjoint_left.2
    intro z hz hz'
    have hZ:=actual_cycle_iterate_maps (finRotate p) B hBMap r.val i hz
    have hZ':f^[r.val] z∈B i'':=actual_cycle_iterate_maps (finRotate p) B hBMap r.val i' hz'
    rw [hr] at hZ
    exact disjoint_left.1 hDis (hBinit hZ) (hB'' ▸ hZ')
  have hBU:(⋃i:Fin p,B i)=(⋃i∈Finset.range p,sourceFlower T (j+1) i):=by
    ext z;constructor
    · intro hz
      obtain ⟨i,hi⟩:=mem_iUnion.1 hz
      by_cases he':i=i₀
      · subst i;rw [hB₀] at hi
        exact mem_iUnion₂.2 ⟨0,Finset.mem_range.2 hp,hi⟩
      have hlt:i.val+1<p:=by have hh:=i.isLt;by_contra! h;exact he' (Fin.ext (by omega))
      exact mem_iUnion₂.2 ⟨i.val+1,Finset.mem_range.2 hlt,
        actual_prefix_PhaseA_flower_eq T (j+1) L he.symm i ▸ hi⟩
    · intro hz
      obtain ⟨i,hi,hz'⟩:=mem_iUnion₂.1 hz
      by_cases hi0:i=0
      · subst i;exact mem_iUnion.2 ⟨i₀,hB₀.symm ▸ hz'⟩
      let l:Fin p:=⟨i-1,by have:=Finset.mem_range.1 hi;omega⟩
      have hli:l.val+1=i:=by dsimp[l];omega
      have hEq':B l=sourceFlower T (j+1) i:=by rw [←hli];exact actual_prefix_PhaseA_flower_eq T (j+1) L he.symm l
      exact mem_iUnion.2 ⟨l,hEq'.symm ▸ hz'⟩
  let i1:Fin p:=⟨0,hp⟩
  have hcB:c∈B i1:=by
    let a:Fin q:=⟨0,by omega⟩
    refine mem_iUnion.2 ⟨a,?_⟩
    change c∈(f^[a.val*p+i1.val+1]) '' littleFill L
    simp only [a,i1,Nat.zero_mul,Nat.zero_add,iterate_one]
    exact ⟨0,h0,criticalIter_zero (by omega) c⟩
  have hZ0:(0:ℂ)∈B i₀:=by
    rw [hB₀]
    exact (actual_AL_stage_central_bush_dynamics T hE j).1
  exact ⟨⟨R,he.symm,y,hy,hbi,hBglob,fun i=>(hBgeom i).1,fun i=>(hBgeom i).2.1,
    fun i=>(hBgeom i).2.2.1,fun i=>(hBgeom i).2.2.2,hBd,hBMap,i₀,hi₀,hB₀,hZ0,hBU,⟨i1,hcB⟩⟩⟩

end GeneralMultibrot.ActualALMeasuredSelection
