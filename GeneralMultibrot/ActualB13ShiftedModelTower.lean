/- Exact bridge from ONE coherent actual normalized model CellState
sequence to the Phase A metric tower. It only shifts the index by one.
Every actual LittleReturn, old marked star union, physical flower
and caller-selected marked end coordinate is retained.
The bound on the central widths is the genuine AL input, not proved
by this transport and not inserted as an unrelated record. -/
module
public import GeneralMultibrot.ActualALBoundedModelCellTower
public import GeneralMultibrot.ActualPhaseABoundedMetricTower
public import GeneralMultibrot.ActualALPhysicalMarkedEndSystem
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex Metric
open GeneralMultibrot GeneralMultibrot.ActualPairedPhysicalStageTower
open GeneralMultibrot.ActualGRBoundedTowerShift GeneralMultibrot.ActualALBoundedModelCellTower
open GeneralMultibrot.ActualPhaseABoundedMetricTower GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAGlobalStarWidths
open GeneralMultibrot.ActualPhaseARelativeAttachment GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualALPhysicalMarkedEndSystem GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.RepellingLandingMotion
open GeneralMultibrot.ParameterRaysCore GeneralMultibrot.ActualParameterBoettcher
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.CanonicalDeckStrip
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 4500000

theorem actual_shifted_model_period (q:ℕ→ℕ)(n:ℕ):
    period (q 0) (fun k=>q (k+1)) n=towerPeriod 1 q (n+1):=by
  induction n with
  | zero=>simp[period,towerPeriod]
  | succ n ih=>
    rw[period,ih]
    rfl

theorem actual_littleFill_period_cast {d p p':ℕ}{c:ℂ}(e:p=p')(L:LittleReturn d c p):
    littleFill (e ▸ L:LittleReturn d c p')=littleFill L:=by cases e;rfl

def actual_return_geom_cast {d p p':ℕ}{c:ℂ}(e:p=p'){L:LittleReturn d c p}(G:ReturnGeom L):
    ReturnGeom (e ▸ L:LittleReturn d c p'):=by cases e;exact G

def actual_cell_system_cast {d p p':ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}
    (e:p=p'){L:LittleReturn d c p}{X X':Set ℂ}(eX:X=X')(C:CellSystem hd c H L X):
    CellSystem hd c H (e ▸ L:LittleReturn d c p') X':=by cases e;cases eX;exact C

theorem actual_cell_system_cast_heq {d p p':ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}
    (e:p=p'){L:LittleReturn d c p}{X X':Set ℂ}(eX:X=X')(C:CellSystem hd c H L X):
    HEq (actual_cell_system_cast e eX C) C:=by cases e;cases eX;rfl

theorem actual_cell_system_cast_anchor {d p p':ℕ}{hd:2≤d}{c:ℂ}{H:ℝ}
    (e:p=p'){L:LittleReturn d c p}{X X':Set ℂ}(eX:X=X')(C:CellSystem hd c H L X):
    (actual_cell_system_cast e eX C).y=C.y:=by cases e;cases eX;rfl

theorem actual_flower_parent_period_cast {d p p' q:ℕ}{c:ℂ}(e:p=p')
    (L:LittleReturn d c (p*q))(i:Fin p'):
    actualFlower (p:=p') (q:=q) (congrArg (fun k:ℕ=>k*q) e ▸ L:LittleReturn d c (p'*q)) i=
      actualFlower L (Fin.cast e.symm i):=by cases e;rfl

/-- Caller M is the exact marked physical end system on the
same chosen stage. Its center is the last critical-value-indexed
physical phase, hence the actual old phase zero in the usual
critical-zero convention. -/
theorem actual_metric_tower_from_same_AL_stages_with_cell_anchors {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    (T:BoundedTower hd E c b)(hE:∀z,E.chart z=parameterPhi d hd z)
    (S:∀n,ControlledStage T n)(A:∀n,CellStateAt S 1 n)
    (hNext:∀n,(A (n+1)).X=(A n).X∪range
      (fun i:Fin (towerPeriod 1 T.relative (n+1))=>(criticalIter d c)^[i.val] (A (n+1)).y))
    {B:ℝ}
    (M:∀n,MarkedSystem {z:ℂ|greenPotential d c z<1}
      (actualFlower (p:=towerPeriod 1 T.relative (n+1)) (q:=T.relative (n+1)) (S (n+1)).P.L))
    (hWidth:∀n,((M n).h (some ⟨towerPeriod 1 T.relative (n+1)-1,
      by have h:0<towerPeriod 1 T.relative (n+1):=(A (n+1)).per.1;omega⟩))⁻¹≤B):
    ∃V:Tower hd c b B,
      V.p₀=T.relative 0∧V.q=(fun n=>T.relative (n+1))∧V.X₀=(A 0).X∧
      (∀n,V.y n=(A (n+1)).y)∧
      (∀n,littleFill (V.L n)=T.zero n)∧
      (∀n,HEq (V.cell n) (A n).cell)∧
      (∀n,(V.cell n).y=(A n).cell.y)∧
      ∃hp:∀n,V.p n=towerPeriod 1 T.relative (n+1),
        (∀n i,V.K n i=actualFlower (p:=towerPeriod 1 T.relative (n+1)) (q:=T.relative (n+1))
          (S (n+1)).P.L (Fin.cast (hp n) i))∧
        (∀n i,V.P n (V.idx n i)=(M n).P (some (Fin.cast (hp n) i)))∧
        (∀n i,V.h n (V.idx n i)=(M n).h (some (Fin.cast (hp n) i))):=by
  let p₀:=T.relative 0
  let q:=fun n=>T.relative (n+1)
  let p:=period p₀ q
  let P:=fun n=>towerPeriod 1 T.relative (n+1)
  let y:=fun n=>(A (n+1)).y
  have hp:∀n,p n=P n:=fun n=>actual_shifted_model_period T.relative n
  let L:∀n,LittleReturn d c (p n):=fun n=>(hp n).symm ▸ (S n).P.L
  have hL n:littleFill (L n)=T.zero n:=
    (actual_littleFill_period_cast (hp n).symm (S n).P.L).trans (S n).fill
  have hMark(n:ℕ):marks d c p₀ q y (A 0).X n=(A n).X:=by
    induction n with
    | zero=>rfl
    | succ n ih=>
      rw[marks,ih,hNext n]
      congr 1
      ext z
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨Fin.cast (hp n) i,rfl⟩
      · rintro ⟨i,rfl⟩
        exact ⟨Fin.cast (hp n).symm i,rfl⟩
  let G:∀n,ReturnGeom (L n):=fun n=>actual_return_geom_cast (hp n).symm (S n).geom
  let C:∀n,CellSystem hd c 1 (L n) (marks d c p₀ q y (A 0).X n):=
    fun n=>actual_cell_system_cast (hp n).symm (hMark n).symm (A n).cell
  let K₀(n:ℕ):Fin (P n)→Set ℂ:=actualFlower (p:=P n) (q:=q n) (S (n+1)).P.L
  let K(n:ℕ):Fin (p n)→Set ℂ:=actualFlower (p:=p n) (q:=q n) (L (n+1))
  have hK(n:ℕ)(i:Fin (p n)):K n i=K₀ n (Fin.cast (hp n) i):=
    actual_flower_parent_period_cast (hp n).symm (S (n+1)).P.L i
  let U:Set ℂ:={z:ℂ|greenPotential d c z<1}
  have hDom(n:ℕ):physicalDomain U (K₀ n)=flowerComplement (p:=p n) (q:=q n) (L (n+1)) 1:=by
    have he:(⋃i:Fin (P n),K₀ n i)=⋃i:Fin (p n),K n i:=by
      ext z
      constructor
      · intro hz
        obtain ⟨i,hi⟩:=mem_iUnion.1 hz
        exact mem_iUnion.2 ⟨Fin.cast (hp n).symm i,by rw[hK];simpa using hi⟩
      · intro hz
        obtain ⟨i,hi⟩:=mem_iUnion.1 hz
        exact mem_iUnion.2 ⟨Fin.cast (hp n) i,(hK n i) ▸ hi⟩
    have hU:U=(outer d c 1)ᶜ:=by
      ext z
      change greenPotential d c z<1 ↔ ¬1≤greenPotential d c z
      exact not_le.symm
    change U\(⋃i:Fin (P n),K₀ n i)=(outer d c 1)ᶜ\(⋃i:Fin (p n),K n i)
    rw[hU,he]
  let idx(n:ℕ):Fin (p n)→Option (Fin (P n)):=fun i=>some (Fin.cast (hp n) i)
  let V:Tower hd c b B:={
    p₀:=p₀
    q:=q
    qBound:=fun n=>T.bound (n+1)
    y:=y
    yPeriod:=fun n=>by
      change ExactPeriodicPoint d c (y n) (p n)
      rw[hp n]
      exact (A (n+1)).per
    X₀:=(A 0).X
    L:=L
    G:=G
    cell:=C
    nest:=fun n=>by rw[hL,hL];exact T.zero_nested hE (Nat.le_succ n)
    I:=fun n=>Option (Fin (P n))
    F:=fun n=>physicalF U (K₀ n)
    P:=fun n=>(M n).P
    h:=fun n=>(M n).h
    sys:=fun n=>by rw[←hDom];exact (M n).S
    idx:=idx
    idxInj:=fun n i j h=>by
      have h' : some (Fin.cast (hp n) i)=some (Fin.cast (hp n) j) := h
      have he := congrArg Fin.val (Option.some.inj h')
      exact Fin.ext (by simpa only[Fin.val_cast] using he)
    φ:=fun n i=>(M n).φ (Fin.cast (hp n) i)
    θ:=fun n i=>(M n).θ (Fin.cast (hp n) i)
    exterior:=fun n i=>by change ExteriorPair (K n i) _ _;rw[hK];exact (M n).ext _
    endMark:=fun n i=>by
      change UniversalEnd (flowerComplement (p:=p n) (q:=q n) (L (n+1)) 1) (𝓝ˢ (K n i))
        ((M n).θ (Fin.cast (hp n) i)) ((M n).P (idx n i)) ((M n).h (idx n i))
      rw[←hDom,hK]
      exact (M n).Uend _
    width:=fun n=>by
      have hPos:0<p n:=by rw[hp n]; exact (A (n+1)).per.1
      have hPos':0<P n:=(A (n+1)).per.1
      change ((M n).h (some (Fin.cast (hp n) ⟨p n-1,by omega⟩)))⁻¹≤B
      have he:Fin.cast (hp n) (⟨p n-1,by omega⟩:Fin (p n))=⟨P n-1,by omega⟩:=
        Fin.ext (by simp[hp n])
      rw[he]
      exact hWidth n }
  refine ⟨V,rfl,rfl,rfl,fun _=>rfl,hL,?_,?_,hp,hK,fun _ _=>rfl,fun _ _=>rfl⟩
  · intro n
    exact actual_cell_system_cast_heq (hp n).symm (hMark n).symm (A n).cell
  · intro n
    exact actual_cell_system_cast_anchor (hp n).symm (hMark n).symm (A n).cell

theorem actual_metric_tower_from_same_AL_stages {d b:ℕ}{hd:2≤d}{E:ExteriorData d}{c:ℂ}
    (T:BoundedTower hd E c b)(hE:∀z,E.chart z=parameterPhi d hd z)
    (S:∀n,ControlledStage T n)(A:∀n,CellStateAt S 1 n)
    (hNext:∀n,(A (n+1)).X=(A n).X∪range
      (fun i:Fin (towerPeriod 1 T.relative (n+1))=>(criticalIter d c)^[i.val] (A (n+1)).y))
    {B:ℝ}
    (M:∀n,MarkedSystem {z:ℂ|greenPotential d c z<1}
      (actualFlower (p:=towerPeriod 1 T.relative (n+1)) (q:=T.relative (n+1)) (S (n+1)).P.L))
    (hWidth:∀n,((M n).h (some ⟨towerPeriod 1 T.relative (n+1)-1,
      by have h:0<towerPeriod 1 T.relative (n+1):=(A (n+1)).per.1;omega⟩))⁻¹≤B):
    ∃V:Tower hd c b B,
      V.p₀=T.relative 0∧V.q=(fun n=>T.relative (n+1))∧V.X₀=(A 0).X∧
      (∀n,V.y n=(A (n+1)).y)∧
      (∀n,littleFill (V.L n)=T.zero n)∧
      (∀n,HEq (V.cell n) (A n).cell)∧
      ∃hp:∀n,V.p n=towerPeriod 1 T.relative (n+1),
        (∀n i,V.K n i=actualFlower (p:=towerPeriod 1 T.relative (n+1)) (q:=T.relative (n+1))
          (S (n+1)).P.L (Fin.cast (hp n) i))∧
        (∀n i,V.P n (V.idx n i)=(M n).P (some (Fin.cast (hp n) i)))∧
        (∀n i,V.h n (V.idx n i)=(M n).h (some (Fin.cast (hp n) i))):=by
  obtain ⟨V,hP,hq,hX,hy,hFill,hC,_,hrest⟩:=
    actual_metric_tower_from_same_AL_stages_with_cell_anchors T hE S A hNext M hWidth
  exact ⟨V,hP,hq,hX,hy,hFill,hC,hrest⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
