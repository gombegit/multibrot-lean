/-
Private general-degree Multibrot. Distinct actual angular gates of a
Jordan cell have pairwise distinct endpoint phases. Sharing the same
left or right endpoint contradicts disjoint open angular intervals;
sharing opposite endpoints gives the already-proved physical
no-double-side contradiction at the actual marked ray.
-/
module
public import GeneralMultibrot.ActualOldGateCardinality

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualTubeSheetSelection GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualOldGateCount GeneralMultibrot.ActualOldGateCardinality
open GeneralMultibrot.ActualCharacteristicGapWidth
noncomputable section
namespace GeneralMultibrot.ActualGateEndpointDistinct
set_option maxHeartbeats 1500000

/-- Exact deck invariance of actual rectangular gate membership. -/
theorem actual_shifted_gate_subset {d:ℕ} (hd:2≤d) {c:ℂ} {Ω:Set ℂ}
    {A B H:ℝ} (h:physicalStrip hd c '' (Ioo 0 H×ˢIoo A B)⊆Ω) (k:ℤ) :
    physicalStrip hd c '' (Ioo 0 H×ˢIoo (A+k) (B+k))⊆Ω := by
  rintro z ⟨⟨t,θ⟩,⟨ht,hθ⟩,rfl⟩
  have hEq:physicalStrip hd c (t,θ)=physicalStrip hd c (t,θ-(k:ℝ)):=by
    simpa [sub_add_cancel] using physical_turn hd c t (θ-(k:ℝ)) k
  rw [hEq]
  exact h ⟨(t,θ-(k:ℝ)),⟨ht,by constructor <;> linarith [hθ.1,hθ.2]⟩,rfl⟩

/-- The true normalized open angular gate family has distinct cap
endpoint phases, even if they are represented in different real turns. -/
theorem actual_distinct_gate_endpoint_phases {d:ℕ} (hd:2≤d) {c:ℂ}
    (hc:c∈multibrotSet d) {Ω:Set ℂ} (hΩ:TauCeti.IsJordanDomain Ω)
    {H:ℝ} (hH:0<H) {ι:Type*} {A B:ι→ℝ}
    (hAB:∀i,A i<B i) (hB1:∀i,B i<A i+1)
    (hDis:Pairwise (fun i j=>Disjoint (phaseAngle '' Ioo (A i) (B i)) (phaseAngle '' Ioo (A j) (B j))))
    (hGate:∀i,physicalStrip hd c '' (Ioo 0 H×ˢIoo (A i) (B i))⊆Ω)
    {b:(ι×Bool)→ℂ}
    (hLand:∀k,endpoint A B k∈landingAngles d hd c (b k))
    (hNo:∀k,Disjoint (actualClosedRay hd c (endpoint A B k) (b k)) Ω) :
    Injective (fun k=>phaseAngle (endpoint A B k)) := by
  have hLeft(i j:ι) (hne:i≠j) (he:phaseAngle (A i)=phaseAngle (A j)):False:=by
    obtain ⟨k,hk⟩:=phaseAngle_eq_iff.mp he
    let θ:ℝ:=(A i+min (B i) (B j+k))/2
    have hAi:A i<B j+k:=by rw [hk];linarith [hAB j]
    have hLo:A i<θ:=by dsimp [θ];linarith [lt_min (hAB i) hAi]
    have hHi:θ<B i:=by dsimp [θ];linarith [min_le_left (B i) (B j+k),lt_min (hAB i) hAi]
    have hHi':θ<B j+k:=by dsimp [θ];linarith [min_le_right (B i) (B j+k),lt_min (hAB i) hAi]
    have hShift:phaseAngle (θ-(k:ℝ))=phaseAngle θ:=by
      simpa [sub_add_cancel] using (phaseAngle_add_int (θ-(k:ℝ)) k).symm
    exact disjoint_left.1 (hDis hne) ⟨θ,⟨hLo,hHi⟩,rfl⟩ ⟨θ-(k:ℝ),⟨by linarith,by linarith⟩,hShift⟩
  have hRight(i j:ι) (hne:i≠j) (he:phaseAngle (B i)=phaseAngle (B j)):False:=by
    obtain ⟨k,hk⟩:=phaseAngle_eq_iff.mp he
    let θ:ℝ:=(B i+max (A i) (A j+k))/2
    have hBi:A j+k<B i:=by rw [hk];linarith [hAB j]
    have hHi:θ<B i:=by dsimp [θ];linarith [max_lt (hAB i) hBi]
    have hLo:A i<θ:=by dsimp [θ];linarith [le_max_left (A i) (A j+k),max_lt (hAB i) hBi]
    have hLo':A j+k<θ:=by dsimp [θ];linarith [le_max_right (A i) (A j+k),max_lt (hAB i) hBi]
    have hShift:phaseAngle (θ-(k:ℝ))=phaseAngle θ:=by
      simpa [sub_add_cancel] using (phaseAngle_add_int (θ-(k:ℝ)) k).symm
    exact disjoint_left.1 (hDis hne) ⟨θ,⟨hLo,hHi⟩,rfl⟩ ⟨θ-(k:ℝ),⟨by linarith,by linarith⟩,hShift⟩
  have hMixed(i j:ι) (he:phaseAngle (A i)=phaseAngle (B j)):False:=by
    obtain ⟨k,hk⟩:=phaseAngle_eq_iff.mp he
    have hL:A j+k<A i:=by rw [hk];linarith [hAB j]
    have hS:physicalStrip hd c '' (Ioo 0 H×ˢIoo (A j+k) (A i))⊆Ω:=by
      rw [hk];exact actual_shifted_gate_subset hd (hGate j) k
    have hLa:A i∈landingAngles d hd c (b (i,false)):=by simpa [endpoint] using hLand (i,false)
    have hN:Disjoint (actualClosedRay hd c (A i) (b (i,false))) Ω:=by simpa [endpoint] using hNo (i,false)
    exact actual_no_double_side_gate hd hc hΩ hL (hAB i) hH hLa hN hS (hGate i)
  intro x y e
  rcases x with ⟨i,s⟩;rcases y with ⟨j,t⟩
  cases s <;> cases t <;> simp [endpoint] at e
  · by_contra h
    exact hLeft i j (fun e=>h (Prod.ext e rfl)) e
  · exact (hMixed i j e).elim
  · exact (hMixed j i e.symm).elim
  · by_contra h
    exact hRight i j (fun e=>h (Prod.ext e rfl)) e

/-- Fully actual finite gate count: disjoint genuine angular gaps in
one physical Jordan old-star cell imply at most the number of actual
adjacent centers, and hence at most the local degree when the
attachment induction gives its exact d-bound. -/
theorem actual_gate_count_le_degree {d:ℕ} (hd:2≤d) {c:ℂ}
    (hc:c∈multibrotSet d) {Ω X:Set ℂ} (hΩ:TauCeti.IsJordanDomain Ω) (hX:X.Finite)
    (hAdj:Nat.card ↥(X∩frontier Ω)≤d)
    {H:ℝ} (hH:0<H) {ι:Type*} [Finite ι] {A B:ι→ℝ}
    (hAB:∀i,A i<B i) (hB1:∀i,B i<A i+1)
    (hDis:Pairwise (fun i j=>Disjoint (phaseAngle '' Ioo (A i) (B i)) (phaseAngle '' Ioo (A j) (B j))))
    (hGate:∀i,physicalStrip hd c '' (Ioo 0 H×ˢIoo (A i) (B i))⊆Ω)
    {b:(ι×Bool)→ℂ} (hb:∀k,b k∈X)
    (hLand:∀k,endpoint A B k∈landingAngles d hd c (b k))
    (hNo:∀k,Disjoint (actualClosedRay hd c (endpoint A B k) (b k)) Ω) : Nat.card ι≤d :=
  (actual_gate_card_le_adjacent_vertices hd hc hΩ hX hH hAB hGate hb hLand hNo
    (actual_distinct_gate_endpoint_phases hd hc hΩ hH hAB hB1 hDis hGate hLand hNo)).trans hAdj

end GeneralMultibrot.ActualGateEndpointDistinct
