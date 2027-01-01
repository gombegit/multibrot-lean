/- Genuine measurable first-hit labels and fixed ordered itineraries
for actual finite harmonic leaf walks. Repeated visits do not affect
the true rank of the first physical contact with each closed island. -/
module
public import GeneralMultibrot.ActualPlanarHarmonicSysFullWalk
public import GeneralMultibrot.ActualFirstHitRanks

@[expose] public section
noncomputable section
open Set Filter Topology Complex MeasureTheory
open scoped Classical Finset
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteFirstHits
open GeneralMultibrot.ActualMeasurableHittingTime GeneralMultibrot.ActualFirstHitRanks
open GeneralMultibrot.ActualPlanarHarmonicSys GeneralMultibrot.ActualClosedHarmonicStrip
open GeneralMultibrot.ActualPlanarHarmonicSysFullWalk GeneralMultibrot.ActualPlanarLevelArch
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.BoundedCoverWidth
namespace GeneralMultibrot.ActualMeasurableFirstHitLabels
set_option maxHeartbeats 7000000

/-- All actual rank/label events, first-hit existence, and fixed
finite ordered itineraries are measurable for true full walks whose
closed physical paths vary jointly continuously. -/
theorem actual_measurable_first_hit_labels {X Isl Λ:Type} [TopologicalSpace X] [Finite Isl]
    [TopologicalSpace Λ] [MeasurableSpace Λ] [OpensMeasurableSpace Λ]
    {A:Arch X Isl} (Z:Sys A Λ) {h:ℝ} (hh:0≤h) {R:Isl}
    (hWalk:∀x,Wk A (Z.v x) (Z.len x) (Z.γ x) (Z.c x) (Z.d x))
    (hEnds:∀x,Z.c x 0=0∧Z.d x (Z.len x-1)=h)
    (hR:∀x,Z.v x 0=some R)
    (hΓ:Continuous (fun p:Λ×Icc (0:ℝ) h=>Z.γ p.1 p.2)):
    (∀(j:ℕ),1≤j→∀J:Isl,MeasurableSet {x|Z.Hits x j∧Z.v x (Z.M x j)=some J})∧
    (∀j:ℕ,1≤j→MeasurableSet {x|Z.Hits x j})∧
    (∀(k:ℕ),1≤k→∀I:Fin k→Isl,
      MeasurableSet {x|Z.Hits x k∧¬Z.Hits x (k+1)∧∀i:Fin k,Z.v x (Z.M x (i+1))=some (I i)}) :=by
  classical
  letI:Fintype Isl:=Fintype.ofFinite Isl
  have hT(J:Isl):∃T:Λ→ℝ,Measurable T∧
      (∀x,0≤T x∧T x≤h+1)∧
      (∀x t,t∈Icc 0 h→Z.γ x t∈A.isle J→T x≤t)∧
      (∀x,T x<h+1→T x∈Icc 0 h∧Z.γ x (T x)∈A.isle J):=by
    obtain ⟨T,hTm,hBounds,hMin,hHit,_⟩:=actual_measurable_minimum_contact hh hΓ (A.closed J)
    refine ⟨T,hTm,hBounds,fun x t ht=>hMin x ⟨t,ht⟩,?_⟩
    intro x hx
    obtain ⟨t,he,hMem⟩:=hHit x hx
    exact ⟨he.symm ▸ t.2,he.symm ▸ hMem⟩
  choose T hTm hBounds hMin hHit using hT
  have hLabel(j:ℕ)(hj:1≤j)(J:Isl):MeasurableSet {x|Z.Hits x j∧Z.v x (Z.M x j)=some J}:=by
    have hEq:{x|Z.Hits x j∧Z.v x (Z.M x j)=some J}=
        {x:Λ|T J x<h+1∧#(Finset.univ.filter fun L=>T L x<T J x)=j}:=by
      ext x
      exact actual_nth_first_hit_iff_rank (hWalk x) (hEnds x).1 (hEnds x).2
        (fun J=>hBounds J x) (fun J=>hMin J x) (fun J=>hHit J x) (hR x) J j hj
    rw [hEq]
    exact measurable_contact_rank T hTm J j h
  have hHits(j:ℕ)(hj:1≤j):MeasurableSet {x|Z.Hits x j}:=by
    have hEq:{x|Z.Hits x j}=⋃J:Isl,{x|Z.Hits x j∧Z.v x (Z.M x j)=some J}:=by
      ext x;constructor
      · intro hx
        obtain ⟨J,hJ,_⟩:=hit_new hj (show ∃ n,j+1≤#(met (Z.v x) n) from by obtain ⟨n,_,hn⟩:=hx;exact ⟨n,hn⟩)
        exact mem_iUnion.2 ⟨J,hx,hJ⟩
      · intro hx;obtain ⟨J,hJ⟩:=mem_iUnion.1 hx;exact hJ.1
    rw [hEq];exact MeasurableSet.iUnion fun J=>hLabel j hj J
  refine ⟨hLabel,hHits,?_⟩
  intro k hk I
  let S: Set Λ:={x|Z.Hits x k ∧ ¬Z.Hits x (k+1)}
  let H(i:Fin k):Set Λ:={x|Z.Hits x (i+1)∧Z.v x (Z.M x (i+1))=some (I i)}
  have hEq:{x|Z.Hits x k∧¬Z.Hits x (k+1)∧∀i:Fin k,Z.v x (Z.M x (i+1))=some (I i)}=S∩⋂i,H i:=by
    ext x;constructor
    · rintro ⟨h1,h2,h3⟩
      refine ⟨⟨h1,h2⟩,mem_iInter.2 fun i=>?_⟩
      exact ⟨by obtain ⟨n,hn,hcount⟩:=h1;exact ⟨n,hn,by have :=i.2;omega⟩,h3 i⟩
    · rintro ⟨⟨h1,h2⟩,h3⟩
      exact ⟨h1,h2,fun i=>(mem_iInter.1 h3 i).2⟩
  rw [hEq]
  exact ((hHits k hk).inter (hHits (k+1) (by omega)).compl).inter (MeasurableSet.iInter fun i=>hLabel (i+1) (by omega) (I i))

/-- Specialization to the physically realized, fully closed harmonic
leaf system among finitely many actual analytic Jordan island disks. -/
theorem actual_planar_harmonic_measurable_itineraries {ι:Type} [Finite ι] {V:Set ℂ} {K:ι→Set ℂ}
    (hV:TauCeti.IsJordanDomain V) (D:∀i,LevelDisk (K i))
    (hNest:∀i,closure (K i)⊆V)
    (hDis:Pairwise (fun i j=>Disjoint (closure (K i)) (closure (K j))))
    (j:ι) (C:RingCoordinates V (closure (K j))) :
    let A:=planarArch hV (fun i=>(D i).jordan) hNest hDis
    ∃F:ℂ→ℂ,ContinuousOn F (closedStrip C.h)∧
      EqOn F (fun z=>C.P (Complex.I*z)) (verticalStrip C.h)∧
      ∃Z:Sys A (Ico (0:ℝ) 1),
        (∀x t,Z.γ x t=closedLeaf F C.h x t)∧(∀x,Z.dom x=Icc 0 C.h)∧
        (∀x,Z.v x 0=some none)∧(∀x,Z.v x (Z.len x)=some (some j))∧
        (∀x,Z.c x 0=0∧Z.d x (Z.len x-1)=C.h)∧
        (∀x,Wk A (Z.v x) (Z.len x) (Z.γ x) (Z.c x) (Z.d x))∧
        (∀x n,n<Z.len x→Z.v x n≠some (some j))∧
        (∀x n,n+1<Z.len x→∃J,Z.v x (n+1)=some J∧
          MapsTo (Z.γ x) (Icc (Z.d x n) (Z.c x (n+1))) (A.isle J))∧
        (∀k:ℕ,1≤k→∀J:Option ι,MeasurableSet {x|Z.Hits x k∧Z.v x (Z.M x k)=some J})∧
        (∀k:ℕ,1≤k→MeasurableSet {x|Z.Hits x k})∧
        (∀(k:ℕ),1≤k→∀I:Fin k→Option ι,
          MeasurableSet {x|Z.Hits x k∧¬Z.Hits x (k+1)∧∀i:Fin k,Z.v x (Z.M x (i+1))=some (I i)}) :=by
  obtain ⟨F,hFc,hFE,Z,hγ,hDom,hR,hEnd,hEnds,hWk,hNo,hPass⟩:=actual_planar_harmonic_sys_full_walk hV D hNest hDis j C
  have hΓ:Continuous (fun p:↥(Ico (0:ℝ) 1)×↥(Icc (0:ℝ) C.h)=>Z.γ p.1 p.2):=by
    have he:(fun p:↥(Ico (0:ℝ) 1)×↥(Icc (0:ℝ) C.h)=>Z.γ p.1 p.2)=(fun p:↥(Ico (0:ℝ) 1)×↥(Icc (0:ℝ) C.h)=>closedLeaf F C.h p.1 p.2):=funext fun p=>hγ _ _
    rw [he];exact closed_leaf_joint_continuous hFc
  obtain ⟨hL,hH,hI⟩:=actual_measurable_first_hit_labels Z C.chart.af.h_pos.le hWk hEnds hR hΓ
  exact ⟨F,hFc,hFE,Z,hγ,hDom,hR,hEnd,hEnds,hWk,hNo,hPass,hL,hH,hI⟩

end GeneralMultibrot.ActualMeasurableFirstHitLabels
