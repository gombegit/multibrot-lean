/-
All-degree actual mixed dynamical paired census. Start at the genuine
global period-one restrictions and repeatedly select one common true
satellite or primitive new return. At a finite stopping level the
same actual normalized models instead have a synchronized nonreturning
or infinite nontrapping primitive principal nest. No modulus or
global parameter rigidity is asserted here.
-/
module
public import GeneralMultibrot.ActualPrimitivePrincipalCensus

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualPairedSatelliteState
open GeneralMultibrot.ActualStrongPairedSatellite GeneralMultibrot.ActualSharedRelativeChartSelection
open GeneralMultibrot.ActualPrimitivePrincipalCensus GeneralMultibrot.ActualSharedRelativeMixedEntry
open GeneralMultibrot.ActualGlobalInitialTracked GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualRepellingPairFiniteCutReduction
namespace GeneralMultibrot.ActualGlobalMixedCensus
set_option maxHeartbeats 4000000

def MixedState (d:ℕ) (hd:2≤d) (a b:ℂ):Type :=
  Σ n:ℕ,StrongPairedReturn d hd a b n

/-- The initial actual noncentral kingdom entered by a true model
pair, at the first common noncentral depth. -/
def EntryStage {d n:ℕ} {hd:2≤d} {a b:ℂ} {S:StrongPairedReturn d hd a b n}
    {C:SharedRelativeCharts S} (T:PrincipalState C 1 1):Prop :=
  0 < T.1∧NoncentralHit hd C.Ca.a (C.Ca.J C.x) 1 T.1∧NoncentralHit hd C.Cb.a (C.Cb.J C.y) 1 T.1∧
  (∀j < T.1,¬NoncentralHit hd C.Ca.a (C.Ca.J C.x) 1 j∧¬NoncentralHit hd C.Cb.a (C.Cb.J C.y) 1 j)∧
  NoncentralKingdomData hd C.Ca.a (C.Ca.J C.x) 1 T.1∧NoncentralKingdomData hd C.Cb.a (C.Cb.J C.y) 1 T.1

/-- A finite level where the actual primitive principal process has
no positive return, or an infinite actual nontrapping principal
nest. The path starts at the actual minimal noncentral kingdom. -/
def MixedStop {d:ℕ} {hd:2≤d} {a b:ℂ} (A:MixedState d hd a b):Prop :=
  ∃C:SharedRelativeCharts A.2,∃T:PrincipalState C 1 1,EntryStage T∧
    ((∃m:ℕ,∃V:ℕ→PrincipalState C 1 1,V 0=T∧(∀i < m,PrincipalNext (V i) (V (i+1)))∧NoReturnAt (V m))∨
      (∃V:ℕ→PrincipalState C 1 1,V 0=T∧(∀i:ℕ,PrincipalNext (V i) (V (i+1)))∧∀i:ℕ,T.1+2*i≤(V i).1))

/-- A true next mixed return with type certificate: a satellite
child containing the old dividing marks, or a primitive child reached
through a finite true shielded principal nest, and genuine model
disjoint phase images. -/
def MixedNext {d:ℕ} {hd:2≤d} {a b:ℂ} (A B:MixedState d hd a b):Prop :=
  ∃r:ℕ,2≤r∧∃T:StrongPairedReturn d hd a b (A.1*r),
    B=⟨A.1*r,T⟩∧littleFill T.base.left.L⊆littleFill A.2.base.left.L∧
    littleFill T.base.right.L⊆littleFill A.2.base.right.L∧
      ∃C:SharedRelativeCharts A.2,
        (C.x∈littleFill T.base.left.L∧C.y∈littleFill T.base.right.L)∨
        (∃E:PrincipalState C 1 1,EntryStage E∧∃m:ℕ,∃V:ℕ→PrincipalState C 1 1,
          V 0=E∧(∀i < m,PrincipalNext (V i) (V (i+1)))∧SharedMinimalReturn (V m) r∧SharedTrapped (V m) r∧
          ∃P:PrimitiveLiftData (s:=r) C,P.new=T)

/-- Every genuine tracked pair has the promised actual next child or
the exact paired nonreturn/infinite-principal alternative. -/
theorem actual_mixed_stop_or_next {d:ℕ} (hd:2≤d)
    {a b:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b)
    (A:MixedState d hd a b):
    MixedStop A∨∃B:MixedState d hd a b,MixedNext A B:=by
  obtain ⟨C⟩:=actual_shared_relative_charts_exists hd ha hb hCut A.2
  rcases actual_shared_relative_satellite_or_primitive_entry hd ha hb hCut C one_pos one_pos with hSat|hPrim
  · obtain ⟨r,hr,T,hA,hB,hx,hy⟩:=hSat
    exact Or.inr ⟨⟨A.1*r,T⟩,r,hr,T,rfl,hA,hB,C,Or.inl ⟨hx,hy⟩⟩
  · obtain ⟨k,hk,hrA,hrB,hBefore,hDataA,hDataB,⟨N⟩⟩:=hPrim
    let E:PrincipalState C 1 1:=⟨k,N⟩
    have hE:EntryStage E:=⟨hk,hrA,hrB,hBefore,hDataA,hDataB⟩
    rcases actual_principal_census hd ha hb hCut E with hFin|hInf
    · obtain ⟨m,V,hV,hStep,hStop⟩:=hFin
      rcases hStop with hNo|hTrap
      · exact Or.inl ⟨C,E,hE,Or.inl ⟨m,V,hV,hStep,hNo⟩⟩
      · obtain ⟨r,hr,hMin,hOrb,⟨P⟩⟩:=hTrap
        exact Or.inr ⟨⟨A.1*r,P.new⟩,r,hr,P.new,rfl,P.nestA,P.nestB,C,Or.inr ⟨E,hE,m,V,hV,hStep,hMin,hOrb,P,rfl⟩⟩
    · exact Or.inl ⟨C,E,hE,Or.inr hInf⟩

theorem actual_mixed_step_period_and_nest {d:ℕ} {hd:2≤d} {a b:ℂ}
    {A B:MixedState d hd a b} (h:MixedNext A B):
    2*A.1≤B.1∧littleFill B.2.base.left.L⊆littleFill A.2.base.left.L∧
      littleFill B.2.base.right.L⊆littleFill A.2.base.right.L:=by
  obtain ⟨r,hr,T,hEq,hA,hB,_⟩:=h
  subst B
  exact ⟨by simpa only [Nat.mul_comm 2 A.1] using Nat.mul_le_mul_left A.1 hr,hA,hB⟩

/-- Every hypothetical indistinguishable repelling-infinite pair has
a complete genuine synchronously nested mixed dynamical census:
finite stopping at a paired primitive nonreturn/infinite-principal
branch, or an infinite marked primitive/satellite sequence of
actual restrictions, with true physical periods at least 2^i.
The remaining MLC issue is geometric/analytic shrinking and
rigidity; it is not hidden in this combinatorial conclusion. -/
theorem actual_global_mixed_finite_or_infinite {d:ℕ} (hd:2≤d)
    {a b:ℂ} (ha:a∈RepellingInfinite d) (hb:b∈RepellingInfinite d) (hCut:Indistinguishable d a b):
    ∃V:ℕ→MixedState d hd a b,
      (V 0).1=1∧littleFill (V 0).2.base.left.L=filledJuliaSet d a∧
      littleFill (V 0).2.base.right.L=filledJuliaSet d b∧
      ((∃m:ℕ,(∀i < m,MixedNext (V i) (V (i+1)))∧MixedStop (V m))∨
        ((∀i:ℕ,MixedNext (V i) (V (i+1)))∧∀i:ℕ,2^i≤(V i).1)):=by
  classical
  obtain ⟨S0,hA,hB⟩:=actual_global_strong_initial hd ha hb
  let A0:MixedState d hd a b:=⟨1,S0⟩
  let next(A:MixedState d hd a b):MixedState d hd a b:=
    if h:MixedStop A then A else Classical.choose ((actual_mixed_stop_or_next hd ha hb hCut A).resolve_left h)
  let V:ℕ→MixedState d hd a b:=fun i=>next^[i] A0
  have hV0:V 0=A0:=rfl
  have hStep(i:ℕ)(h:¬MixedStop (V i)):MixedNext (V i) (V (i+1)):=by
    have he:V (i+1)=next (V i):=by simp only [V,iterate_succ_apply']
    rw [he]
    simpa only [next,dif_neg h] using Classical.choose_spec ((actual_mixed_stop_or_next hd ha hb hCut (V i)).resolve_left h)
  refine ⟨V,by rw [hV0],hA,hB,?_⟩
  by_cases h:∃i:ℕ,MixedStop (V i)
  · let m:=Nat.find h
    exact Or.inl ⟨m,fun i hi=>hStep i (fun he=>(not_le_of_gt hi) (Nat.find_min' h he)),Nat.find_spec h⟩
  · have hN(i:ℕ):MixedNext (V i) (V (i+1)):=hStep i (fun e=>h ⟨i,e⟩)
    refine Or.inr ⟨hN,?_⟩
    intro i
    induction i with
    | zero=>simp [hV0,A0]
    | succ i ih=>
      have he:2*(V i).1≤(V (i+1)).1:=(actual_mixed_step_period_and_nest (hN i)).1
      rw [pow_succ,Nat.mul_comm]
      exact (Nat.mul_le_mul_left 2 ih).trans he

end GeneralMultibrot.ActualGlobalMixedCensus
