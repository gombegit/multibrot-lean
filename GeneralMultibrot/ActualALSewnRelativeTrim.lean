/- Recovered relative trim draft, not reverified. -/
module
public import GeneralMultibrot.ActualALSewnRelativeThin
public import GeneralMultibrot.ActualALSewnOuterTrimRetraction
public import GeneralMultibrot.ActualALTrimCoverBundle
public import GeneralMultibrot.ActualALFullTargetTrimRadial
public import GeneralMultibrot.ActualALSewnTrimRegularClosure
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval
open scoped Classical
open GeneralMultibrot GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualGRBoundedTowerShift
open GeneralMultibrot.ActualPairedPhysicalStageTower GeneralMultibrot.ActualGRArbitraryPrefixGeometry
open GeneralMultibrot.ActualGRArbitraryBaseTower GeneralMultibrot.ActualGRLocalReturnShrink
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualALMeasuredSelection
open GeneralMultibrot.ActualALSewnRegularCover GeneralMultibrot.ActualALThinIslandSeparation
open GeneralMultibrot.ActualALSewnSimultaneousMarks
open GeneralMultibrot.ActualALSewnRelativePaletteGeometry GeneralMultibrot.ActualALSewnThinSetup
open GeneralMultibrot.ActualALSewnRelativeThin GeneralMultibrot.ActualALSewnOuterTrimSetup
open GeneralMultibrot.ActualALTrimCoverBundle GeneralMultibrot.ActualALSewnUpperCollarGeometry
open GeneralMultibrot.PrimitiveFiniteStripLiftPeriod
open GeneralMultibrot.ActualALProperThinComponents GeneralMultibrot.ActualALSewnDiscreteBase
open GeneralMultibrot.ActualALSewnPhysicalDiskLabels GeneralMultibrot.ActualALSewnPhysicalDiskFamily
open GeneralMultibrot.ActualALFullTargetTrimRadial GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.ActualALProperTrimCover GeneralMultibrot.ActualALSewnTrimRegularClosure
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualALEnlargedCollarClamp (sewnLarge)
namespace GeneralMultibrot.ActualALSewnRelativeTrim
set_option autoImplicit false
set_option maxHeartbeats 4400000
variable {d base b:ℕ}{hd:2≤d}{E:ExteriorData d}{c e:ℂ}
variable {T:PhysicalTower d hd E c e base}{j:ℕ}{G:StageCyclicData T j}{V:Set ℂ}
variable {A₀:FilledEnd (G.Y V 0) (G.K 0)}{N level:ℕ}(A:PhysicalLagContext G V A₀ N)
variable {T':BoundedTower hd E A.support.a b}(M:RelativeLagModel A level T')
variable (s:ℕ)(U:RelativeFineTimeData A M (s*(towerPeriod 1 T'.relative (level+1))))
variable [NeZero (towerPeriod 1 T'.relative (level+1))]
variable (B:PaletteGeometry A M s U)(w:target U.R)
variable {ρ:Fin (towerPeriod 1 T'.relative (level+1))→ℝ}{δ:ℝ}(F:RelativeThin A M s U B w ρ δ)
variable (L:LowSystem (M.marked.B.S).S)(η:ℝ)

def cutHeight:Option (Fin (towerPeriod 1 T'.relative (level+1)))→ℝ
  | none=>0
  | some j=>F.thin.r (ZMod.finEquiv (towerPeriod 1 T'.relative (level+1)) j)

structure RelativeTrim where
  collars:UpperCollars B.D w F.thin.M
  collarR:∀i,collars.r i=F.thin.r i
  collarBig:∀i,collars.big i=(F.thin.r i+L.k (some (phase i)))/2
  collarExact:∀i,collars.large i=sewnLarge (R:=U.R) (M.marked.B.S).S L (cutHeight A M s U B w F) i
  contourExact:∀i (z:Strip (collars.big i)),(collars.pr i z:ℂ)=(M.marked.B.S).P (some (phase i)) z.val
  r₀:ℝ
  r₀pos:0<r₀
  r₀low:r₀<L.k none/2
  r₀cut:r₀<η
  V:Set ℂ
  jordan:TauCeti.IsJordanDomain V
  outerSub:closure V⊆(A.time.A 0).D
  innerSub:∀i,closure (F.thin.M.V i)⊆V
  largeSub:∀i,((↑):target U.R→ℂ) '' collars.large i⊆V
  outside:(A.time.A 0).D\closure V=(M.marked.B.S).P none '' S r₀
  boundary:frontier V=(fun x:ℝ=>(M.marked.B.S).P none ((x:ℂ)+(r₀:ℂ)*Complex.I)) '' Icc 0 1
  outerSupport:ℝ
  outerSupportLt:2*r₀<outerSupport
  outerSupportLow:outerSupport<L.k none
  outerRetraction:C(unitInterval×↥(target U.R),↥(target U.R))
  outerStart:∀x,outerRetraction (0,x)=x
  outerEnd:∀x,(outerRetraction (1,x):ℂ)∈V
  outerPres:∀s (x:target U.R),(x:ℂ)∈V→(outerRetraction (s,x):ℂ)∈V
  outerFix:∀s (x:target U.R),(x:ℂ)∉(M.marked.B.S).P none '' S outerSupport→ outerRetraction (s,x)=x
  outerStay:∀s (x:target U.R),(x:ℂ)∈(M.marked.B.S).P none '' S outerSupport→(outerRetraction (s,x):ℂ)∈(M.marked.B.S).P none '' S outerSupport
  outerDis:∀i,Disjoint (((↑):target U.R→ℂ) '' collars.large i) ((M.marked.B.S).P none '' S outerSupport)
  outerFixLarge:∀i s (x:target U.R),x∈collars.large i→ outerRetraction (s,x)=x
  sourceOpen:IsOpen (region (A.time.A (s*(towerPeriod 1 T'.relative (level+1)))).D V U.R.G)
  sourceCompact:IsCompact (closure (region (A.time.A (s*(towerPeriod 1 T'.relative (level+1)))).D V U.R.G))
  sourceClosureEq:closure (region (A.time.A (s*(towerPeriod 1 T'.relative (level+1)))).D V U.R.G)=region (A.time.A (s*(towerPeriod 1 T'.relative (level+1)))).D (closure V) U.R.G
  sourceSimple:IsSimplyConnected (region (A.time.A (s*(towerPeriod 1 T'.relative (level+1)))).D V U.R.G)
  bundle:TrimCoverBundle B.D w F.thin.M F.F V
  regularClosure:closure (physicalDomain (region (A.time.A (s*(towerPeriod 1 T'.relative (level+1)))).D V U.R.G)
    (fun j:Fin U.P.m=>closedDisk B.D w F.thin.M (F.F j)))⊆source U.R
  originalTrimEq:trimmed (M.marked.B.S).S L (fun _=>0)=physicalDomain (A.time.A 0).D (targetPalette A M)
  thinTrimEq:trimmed (M.marked.B.S).S L (fullCut (fun j=>F.thin.r (ZMod.finEquiv (towerPeriod 1 T'.relative (level+1)) j)) r₀)=thinTarget B.D w F.thin.M V
  radial:trimmed (M.marked.B.S).S L (fun _=>0)≃ₜtrimmed (M.marked.B.S).S L (fullCut (fun j=>F.thin.r (ZMod.finEquiv (towerPeriod 1 T'.relative (level+1)) j)) r₀)
  radialForward:∀x,(radial x:ℂ)=radialMap (M.marked.B.S).S L (fun _=>0)
    (fun i=>radialPush (fullCut (fun j=>F.thin.r (ZMod.finEquiv (towerPeriod 1 T'.relative (level+1)) j)) r₀ i) (L.k i/2)) x
  radialInverse:∀x,(radial.symm x:ℂ)=radialMap (M.marked.B.S).S L (fullCut (fun j=>F.thin.r (ZMod.finEquiv (towerPeriod 1 T'.relative (level+1)) j)) r₀)
    (fun i=>radialPull (fullCut (fun j=>F.thin.r (ZMod.finEquiv (towerPeriod 1 T'.relative (level+1)) j)) r₀ i) (L.k i/2)) x

theorem actual_relative_trim (hη:0<η)(hρ:∀i,ρ i≤L.k (some i)/2)
    {W₀:Set ℂ}(hW₀:IsCompact W₀)(hW₀B:W₀⊆(A.time.A 0).D):
    ∃Z:RelativeTrim A M s U B w F L η,W₀⊆Z.V:=by
  let n:=towerPeriod base T.q (j+1)
  have hCV:Disjoint (G.Y V 0) (criticalValueSet d c (n*(s*(towerPeriod 1 T'.relative (level+1))))):=M.marked.cv 0 _
  let a:=cutHeight A M s U B w F
  have ha:∀i:ZMod (towerPeriod 1 T'.relative (level+1)),a (some (phase i))=F.thin.r i:=by
    intro i
    change F.thin.r (ZMod.finEquiv (towerPeriod 1 T'.relative (level+1)) (phase i))=F.thin.r i
    rw[phase,(ZMod.finEquiv (towerPeriod 1 T'.relative (level+1))).apply_symm_apply]
  have hA:∀i:ZMod (towerPeriod 1 T'.relative (level+1)),0<a (some (phase i))∧a (some (phase i))<L.k (some (phase i)):=by
    intro i;rw[ha]
    exact ⟨(F.thin.hR i).1,(F.thin.hR i).2.2.trans ((hρ (phase i)).trans_lt (half_lt_self (L.pos _)))⟩
  have hV:∀i,F.thin.M.V i=(targetPalette A M) (phase i)∪(M.marked.B.S).P (some (phase i)) '' S (a (some (phase i))):=by
    intro i;rw[ha];exact F.thin.hV i
  have hFr:∀i,frontier (F.thin.M.V i)=(fun x:ℝ=>(M.marked.B.S).P (some (phase i)) ((x:ℂ)+(a (some (phase i)):ℂ)*Complex.I)) '' Icc 0 1:=by
    intro i;rw[ha];exact F.thin.hFr i
  obtain ⟨collars,hrG,hBig,hLarge,hPr,r₀,hr₀,hr₀L,hr₀η,J,hJ₀,hJD,hWJ,hIn,hLargeIn,hOuter,hBoundary,hFrReg,
    hGeometry,b₀,hb₀,hb₀L,T₀,hT0,hT1,hTPres,hTFix,hTStay,hTDis,hTLarge⟩:=actual_outer_trim_setup_with_retraction B.D w F.thin.M B.targetHoles (M.marked.B.S).S L (M.marked.B.S).exhaust a
      hd hCV hA F.thin.hJ F.thin.hJV hV hFr B.punctureSub B.punctureCount hη hW₀ hW₀B
  obtain ⟨hUo,_,hUc,hCl,hClEq,_,hUi,hUs⟩:=hGeometry
  have hPunctOpen:punctures U.R⊆⋃i:ZMod (towerPeriod 1 T'.relative (level+1)),F.thin.M.V i:=by
    intro z hz
    obtain ⟨j,hj⟩:=mem_iUnion.1 (B.punctureSub hz)
    let i:=ZMod.finEquiv (towerPeriod 1 T'.relative (level+1)) j
    have hi:phase i=j:=(ZMod.finEquiv (towerPeriod 1 T'.relative (level+1))).symm_apply_apply j
    have hQ:(targetPalette A M) (phase i)⊆F.thin.M.V i:=by rw[F.thin.hV];exact subset_union_left
    exact mem_iUnion.2 ⟨i,hQ (hi.symm ▸ hj)⟩
  have hPunct:punctures U.R⊆⋃i:ZMod (towerPeriod 1 T'.relative (level+1)),closure (F.thin.M.V i):=hPunctOpen.trans (iUnion_mono fun _=>subset_closure)
  have hrh:∀i:ZMod (towerPeriod 1 T'.relative (level+1)),F.thin.r i<(M.marked.B.S).h (some (phase i)):=fun i=>
    (F.thin.hR i).2.1.trans_le (half_le_self ((M.marked.B.S).S.pos _).le)
  have hr₀h:r₀<(M.marked.B.S).h none:=hr₀L.trans_le ((half_le_self (L.pos _).le).trans ((L.half _).trans (half_le_self ((M.marked.B.S).S.pos _).le)))
  obtain ⟨bundle⟩:=actual_trim_cover_bundle B.D w F.thin.M F.F J hd hCV U.P.count
    F.thin.hJ F.thin.hJV F.thin.hReg F.thin.hVDis hJ₀ hJD hIn hPunct
    (fun i:ZMod (towerPeriod 1 T'.relative (level+1))=>(M.marked.B.S).S.af (some (phase i))) (fun i=>(F.thin.hR i).1) hrh F.thin.hFr F.thin.hFReg
    ((M.marked.B.S).P none) ((M.marked.B.S).h none) r₀ ((M.marked.B.S).S.af none) hr₀ hr₀h hBoundary hFrReg hUo hUs hUc hUi
  have hRegCl:closure (physicalDomain (region (A.time.A (s*(towerPeriod 1 T'.relative (level+1)))).D J U.R.G)
      (fun j:Fin U.P.m=>closedDisk B.D w F.thin.M (F.F j)))⊆source U.R:=by
    rw[bundle.exactSource]
    exact actual_thin_regular_closure B.D w F.thin.M hd F.thin.hJ F.thin.hJV F.thin.hReg hCl hPunctOpen
  let y:Fin (towerPeriod 1 T'.relative (level+1))→ℝ:=fun j=>F.thin.r (ZMod.finEquiv (towerPeriod 1 T'.relative (level+1)) j)
  have hy:∀j,0<y j∧y j<L.k (some j)/2:=by
    intro j
    let i:=ZMod.finEquiv (towerPeriod 1 T'.relative (level+1)) j
    have hi:phase i=j:=(ZMod.finEquiv (towerPeriod 1 T'.relative (level+1))).symm_apply_apply j
    refine ⟨(F.thin.hR i).1,?_⟩
    change F.thin.r i<L.k (some j)/2
    exact (F.thin.hR i).2.2.trans_le (hi ▸ hρ (phase i))
  have hT:∀i:ZMod (towerPeriod 1 T'.relative (level+1)),F.thin.M.V i=(targetPalette A M) (phase i)∪(M.marked.B.S).P (some (phase i)) '' S (y (phase i))∧
      frontier (F.thin.M.V i)=(fun x:ℝ=>(M.marked.B.S).P (some (phase i)) ((x:ℂ)+(y (phase i):ℂ)*Complex.I)) '' Icc 0 1:=
    fun i=>⟨hV i,hFr i⟩
  obtain ⟨hEq0,hEqA,Rad,hRad,hRadInv⟩:=
    actual_full_trim_radial (M.marked.B.S).S L F.thin.M.V y r₀ B.targetHoles hJ₀ hJD hr₀ hr₀L hOuter hBoundary hy hT
  exact ⟨⟨collars,fun i=>(hrG i).trans (ha i),fun i=>by rw[hBig,ha],hLarge,hPr,
    r₀,hr₀,hr₀L,hr₀η,J,hJ₀,hJD,hIn,hLargeIn,hOuter,hBoundary,b₀,hb₀,hb₀L,T₀,hT0,hT1,hTPres,hTFix,hTStay,hTDis,hTLarge,hUo,hUc,hClEq,hUs,bundle,hRegCl,
    hEq0,hEqA,Rad,hRad,hRadInv⟩,hWJ⟩

end GeneralMultibrot.ActualALSewnRelativeTrim
