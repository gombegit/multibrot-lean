/-
The genuine literal KL dynasty satisfies every enlargement
hypothesis of the checked finite-fiber telescope. Consequently
any consecutive subsegment extending through J levels has
true maps and all-fiber bounds ≤d^J in the original model.
-/
module
public import GeneralMultibrot.ActualKLDynastyFiberBounds
public import GeneralMultibrot.ActualKLRelativeGrowth

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualKLFiberTelescope GeneralMultibrot.ActualKLDynastyFiberBounds
open GeneralMultibrot.ActualKLDynastyNest GeneralMultibrot.ActualKLTravelTimes
open GeneralMultibrot.ActualPairedModifiedNest GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualPrimitiveSmallCap
open GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualKLAllDynastyTelescopes
set_option maxHeartbeats 6000000

def alternating (a b:ℕ→ℕ) (i:ℕ):ℕ:=if i%2=0 then a (i/2) else b (i/2)
@[simp] theorem alternating_even (a b:ℕ→ℕ) (i:ℕ):alternating a b (2*i)=a i:=by
  simp [alternating,show 2*i%2=0 by omega,show (2*i)/2=i by omega]
@[simp] theorem alternating_odd (a b:ℕ→ℕ) (i:ℕ):alternating a b (2*i+1)=b i:=by
  simp [alternating,show (2*i+1)%2=1 by omega,show (2*i+1)/2=i by omega]

theorem every_even_or_odd (i:ℕ):(∃j,i=2*j)∨(∃j,i=2*j+1):=by
  let j:=i/2
  have h:=Nat.mod_add_div i 2
  have hM:=Nat.mod_lt i (by decide:0 < 2)
  rcases le_or_gt (i%2) 0 with hp|hp
  · exact Or.inl ⟨j,by dsimp [j];omega⟩
  · exact Or.inr ⟨j,by dsimp [j];omega⟩

/-- Literal central/castle/king extension depths at all stages
are explicitly determined from actual dynasty indices. -/
theorem actual_kl_dynasty_enlargement_chain {d n:ℕ} (hd:2≤d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    {V W:ℕ→PrincipalState C R R'} {r k t:ℕ→ℕ}
    (h:∀i:ℕ,PairedKLDynastyStep (V i) (W i) (V (i+1)) (r i) (k i) (t i)):
    ∃depth enlargement time:ℕ→ℕ,
      (∀i,depth (2*i)=(V i).1+1∧depth (2*i+1)=(W i).1+1)∧
      enlargement 0=(V 0).1+1∧
      (∀i,enlargement (2*i+1)=(V i).1+1∧enlargement (2*(i+1))=(V i).1+r i*k i+1)∧
      (∀i,time (2*i)=r i∧time (2*i+1)=t i)∧
      (∀i,enlargement i≤depth i)∧
      (∀i,depth (i+1)=depth i+time i)∧
      (∀i,enlargement (i+1)≤enlargement i+time i)∧
      (∀i,criticalOrbit d C.Ca.a (time i)∈centralPiece hd C.Ca.a (C.Ca.J C.x) R (depth i))∧
      (∀i,FiberBound ((criticalIter d C.Ca.a)^[time i])
        (centralPiece hd C.Ca.a (C.Ca.J C.x) R (enlargement i+time i))
        (centralPiece hd C.Ca.a (C.Ca.J C.x) R (enlargement i)) d):=by
  let vd(i:ℕ):ℕ:=(V i).1+1
  let wd(i:ℕ):ℕ:=(W i).1+1
  let u(i:ℕ):ℕ:=(V i).1+r i*k i+1
  let ev:ℕ→ℕ:=fun i=>match i with | 0 => vd 0 | j+1 => u j
  let depth:=alternating vd wd
  let enlargement:=alternating ev vd
  let time:=alternating r t
  have hW(i:ℕ):(W i).1=(V i).1+r i:=(h i).2.2.2.2.1.1
  have hA(i:ℕ):(V (i+1)).1=(W i).1+t i:=(h i).2.2.2.2.2.1.1
  have hEvenExt(i:ℕ):enlargement (2*i)=ev i:=alternating_even _ _ _
  have hOddExt(i:ℕ):enlargement (2*i+1)=vd i:=alternating_odd _ _ _
  refine ⟨depth,enlargement,time,fun i=>⟨alternating_even _ _ _,alternating_odd _ _ _⟩,?_,
    fun i=>⟨hOddExt i,by rw [hEvenExt]⟩,
    fun i=>⟨alternating_even _ _ _,alternating_odd _ _ _⟩,?_,?_,?_,?_,?_⟩
  · exact hEvenExt 0
  · intro i
    rcases every_even_or_odd i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [hEvenExt,show depth (2*j)=vd j from alternating_even _ _ _]
      cases j with
      | zero => rfl
      | succ j =>
        change u j≤vd (j+1)
        have h1:=hW j
        have h2:=hA j
        have h3: r j*k j<t j:=(h j).2.2.1
        dsimp [u,vd]
        omega
    · rw [hOddExt,show depth (2*j+1)=wd j from alternating_odd _ _ _]
      have h1:=hW j
      dsimp [vd,wd]
      omega
  · intro i
    rcases every_even_or_odd i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [show depth (2*j+1)=wd j from alternating_odd _ _ _,show depth (2*j)=vd j from alternating_even _ _ _,
        show time (2*j)=r j from alternating_even _ _ _]
      have h1:=hW j
      dsimp [vd,wd]
      omega
    · rw [show 2*j+1+1=2*(j+1) by omega,
        show depth (2*(j+1))=vd (j+1) from alternating_even _ _ _,
        show depth (2*j+1)=wd j from alternating_odd _ _ _,show time (2*j+1)=t j from alternating_odd _ _ _]
      have h1:=hA j
      dsimp [vd,wd]
      omega
  · intro i
    rcases every_even_or_odd i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [hOddExt,hEvenExt,show time (2*j)=r j from alternating_even _ _ _]
      cases j with
      | zero => change vd 0≤vd 0+r 0;omega
      | succ j =>
        change vd (j+1)≤u j+r (j+1)
        have h1:=hA j
        have h2:=hW j
        have ht: t j≤r (j+1):=(actual_paired_kl_time_inequalities hd (h j) (h (j+1))).1
        have hKr:r j≤r j*k j:=Nat.le_mul_of_pos_right _ (h j).2.1
        dsimp [vd,u]
        omega
    · rw [show 2*j+1+1=2*(j+1) by omega,hEvenExt,hOddExt,
        show time (2*j+1)=t j from alternating_odd _ _ _]
      change u j≤vd j+t j
      have ht:r j*k j<t j:=(h j).2.2.1
      dsimp [u,vd]
      omega
  · intro i
    rcases every_even_or_odd i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [show depth (2*j)=vd j from alternating_even _ _ _,show time (2*j)=r j from alternating_even _ _ _]
      exact (h j).2.2.2.1.1
    · rw [show depth (2*j+1)=wd j from alternating_odd _ _ _,show time (2*j+1)=t j from alternating_odd _ _ _]
      exact (h j).2.2.2.2.2.1.2.1.2.1
  · intro i
    rcases every_even_or_odd i with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [hEvenExt,show time (2*j)=r j from alternating_even _ _ _]
      cases j with
      | zero =>
        change FiberBound ((criticalIter d C.Ca.a)^[r 0])
          (centralPiece hd C.Ca.a (C.Ca.J C.x) R ((V 0).1+1+r 0))
          (centralPiece hd C.Ca.a (C.Ca.J C.x) R ((V 0).1+1)) d
        exact (actual_shielded_child_all_fiber_bound hd (show 0 < r 0 by have :=(h 0).1;omega)
          (V 0).2.ha (V 0).2.hx (V 0).2.hR (V 0).2.avoidA (h 0).2.2.2.1.1
          (fun i hi hir hz=>(h 0).2.2.2.1.2.2 i hi hir |>.1
            (actual_fixed_central_piece_antitone hd (V 0).2.ha.1 (V 0).2.hx (V 0).2.hR (by omega) hz))).2
      | succ j =>
        exact actual_kl_dynasty_first_child_extension_bounds hd (h j) (h (j+1))
    · rw [hOddExt,show time (2*j+1)=t j from alternating_odd _ _ _]
      exact actual_kl_dynasty_king_extension_bounds hd (h j)

/-- Every starting level in the real dynasty admits the genuine
consecutive-domain telescope. This supplies the d^5 collar-degree
bound in KL §2.6 when five or fewer segments are traversed. -/
theorem actual_kl_dynasty_all_telescope_bounds {d n:ℕ} (hd:2≤d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    {V W:ℕ→PrincipalState C R R'} {r k t:ℕ→ℕ}
    (h:∀i:ℕ,PairedKLDynastyStep (V i) (W i) (V (i+1)) (r i) (k i) (t i)):
    ∃depth enlargement time:ℕ→ℕ,
      (∀i,depth (2*i)=(V i).1+1∧depth (2*i+1)=(W i).1+1)∧
      enlargement 0=(V 0).1+1∧
      (∀i,enlargement (2*i+1)=(V i).1+1∧enlargement (2*(i+1))=(V i).1+r i*k i+1)∧
      (∀i,time (2*i)=r i∧time (2*i+1)=t i)∧
      (∀j:ℕ,∃travel:ℕ→ℕ,travel 0=0∧(∀i,travel (i+1)=travel i+time (j+i))∧
        ∀i:ℕ,enlargement (j+i)≤enlargement j+travel i∧enlargement j+travel i≤depth (j+i)∧
        MapsTo ((criticalIter d C.Ca.a)^[travel i])
          (centralPiece hd C.Ca.a (C.Ca.J C.x) R (enlargement j+travel i))
          (centralPiece hd C.Ca.a (C.Ca.J C.x) R (enlargement j))∧
        FiberBound ((criticalIter d C.Ca.a)^[travel i])
          (centralPiece hd C.Ca.a (C.Ca.J C.x) R (enlargement j+travel i))
          (centralPiece hd C.Ca.a (C.Ca.J C.x) R (enlargement j)) (d^i)):=by
  obtain ⟨depth,enlargement,time,hdp,he0,henl,htim,hE,hD,hExtD,hHit,hExt⟩:=
    actual_kl_dynasty_enlargement_chain hd h
  refine ⟨depth,enlargement,time,hdp,he0,henl,htim,fun j=>?_⟩
  exact actual_kl_telescope_fiber_bound hd (V 0).2.ha (V 0).2.hx (V 0).2.hR
    (fun i=>depth (j+i)) (fun i=>enlargement (j+i)) (fun i=>time (j+i))
    (fun i=>hE (j+i)) (fun i=>by simpa only [Nat.add_assoc] using hD (j+i))
    (fun i=>by simpa only [Nat.add_assoc] using hExtD (j+i)) (fun i=>hHit (j+i)) (fun i=>hExt (j+i))

end GeneralMultibrot.ActualKLAllDynastyTelescopes
