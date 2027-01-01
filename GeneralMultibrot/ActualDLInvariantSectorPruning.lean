/-
Actual dynamical survivor pruning for DL W4 in every degree.
Countable removed sectors are exactly the angular lifts of the
actual chosen forbidden ray-pair sectors; each physical frontier
meets filled material at only its one genuine landing vertex.
Adapted from Kurik WvB (pinned 1927e00ddc59c199d6968d699b3ab8f20c5e8296,
Apache-2.0), replacing the binary preimages by all degree-d lifts.
-/
module
public import GeneralMultibrot.ActualDLContinuumPruning
public import GeneralMultibrot.ActualDLSectorPullbacks
public import GeneralMultibrot.ActualRawStripNesting
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDLContinuumPruning GeneralMultibrot.ActualDLSectorPullbacks
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.CutTopology
open GeneralMultibrot.PrimitiveMarkedContacts GeneralMultibrot.DynamicalRays
open GeneralMultibrot.ActualOrbitPortraitUnlink
namespace GeneralMultibrot.ActualDLInvariantSectorPruning
set_option maxHeartbeats 2400000

/-- One actual angular sector has all its open frontier material
in the filled Julia set at its genuine singleton landing. -/
theorem actual_sector_pruning_geometry {d:ℕ}(hd:2≤d){c x:ℂ}(hc:c∈multibrotSet d)
    {A B:ℝ}(hAB:A<B)(hB1:B<A+1)
    (hA:A∈landingAngles d hd c x)(hB:B∈landingAngles d hd c x)
    {E:Set ℂ}(hE:E⊆filledJuliaSet d c):
    IsOpen (inside hd c x A B)∧IsPreconnected (inside hd c x A B)∧
    (inside hd c x A B\E).Nonempty∧(frontier (inside hd c x A B)∩E).Subsingleton:=by
  let S:=inside hd c x A B
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 x):=by
    simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 x):=by
    simp only [physicalStrip_eq_angle_ray];exact hB
  obtain ⟨hSo,_,_,_,hLeft,_⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  let z:=physicalStrip hd c (1,(A+B)/2)
  have hz:z∈S:=hLeft ⟨(1,(A+B)/2),⟨one_pos,⟨by linarith,by linarith⟩⟩,rfl⟩
  have hzN:z∉E:=fun he=>by
    have hG:=greenPotential_zero_of_mem_filled hd (hE he)
    change greenPotential d c (physicalStrip hd c (1,(A+B)/2))=0 at hG
    rw[physicalStrip_green hd hc one_pos] at hG
    norm_num at hG
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  have hFront:frontier S⊆cut hd c x A B:=by
    intro w hw
    have hOpen:IsOpen S:=hSo
    rw[hOpen.frontier_eq] at hw
    exact (closure_comp hLine.1 _ hw.1).resolve_left hw.2
  refine ⟨hSo,isPreconnected_connectedComponentIn,⟨z,hz,hzN⟩,?_⟩
  intro u hu v hv
  have hu':u∈filledJuliaSet d c∩cut hd c x A B:=⟨hE hu.2,hFront hu.1⟩
  have hv':v∈filledJuliaSet d c∩cut hd c x A B:=⟨hE hv.2,hFront hv.1⟩
  have hLineEq:filledJuliaSet d c∩cut hd c x A B={x}:=hLine.2
  rw[hLineEq,mem_singleton_iff] at hu' hv'
  exact hu'.trans hv'.symm

/-- Actual points which survive all marked forbidden sectors under
the selected genuine return time. -/
def survivor {d:ℕ}{hd:2≤d}{c:ℂ}{ι:Type*}(m:ℕ)
    (x:ι→ℂ)(A B:ι→ℝ)(E:Set ℂ):Set ℂ:=
  {z|z∈E∧∀j:ℕ,∀i:ι,(criticalIter d c)^[j*m] z∉inside hd c (x i) (A i) (B i)}

/-- Exact physical full compact invariant survivor, allowing any
countable family of true forbidden sectors. In particular all
d-1 excluded regions and all their inverse sectors are retained,
not just the extreme pair. The critical orbit is assumed to avoid
the selected sectors and their landed vertices; this premise will
be verified by the marked tower in the physical tree specialization. -/
theorem actual_invariant_sector_survivor {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {ι:Type}[Countable ι](x:ι→ℂ)(A B:ι→ℝ)
    (hAB:∀i,A i<B i)(hB1:∀i,B i<A i+1)
    (hA:∀i,A i∈landingAngles d hd c (x i))(hB:∀i,B i∈landingAngles d hd c (x i))
    (hCrit:∀i:ι,∀j:ℕ,(criticalIter d c)^[j] c∉inside hd c (x i) (A i) (B i))
    (hReg:∀i:ι,∀j:ℕ,(criticalIter d c)^[j] c≠x i)
    (m:ℕ){E:Set ℂ}(hE:IsCompact E)(hEc:IsConnected E)(hEf:IsPreconnected Eᶜ)
    (hEK:E⊆filledJuliaSet d c)(hEM:MapsTo ((criticalIter d c)^[m]) E E)
    {e:ℂ}(he:e∈survivor (hd := hd) (c := c) m x A B E):
    let T:=survivor (hd := hd) (c := c) m x A B E
    IsCompact T∧IsConnected T∧IsPreconnected Tᶜ∧MapsTo ((criticalIter d c)^[m]) T T:=by
  classical
  let f:=criticalIter d c
  let T:=survivor (hd := hd) (c := c) m x A B E
  let P:(ι×ℕ×ℤ)→ℂ→Prop:=fun i w=>
    (f^[i.2.1*m]) w=x i.1∧
      (A i.1+(i.2.2:ℝ))/(d:ℝ)^(i.2.1*m)∈landingAngles d hd c w∧
      (B i.1+(i.2.2:ℝ))/(d:ℝ)^(i.2.1*m)∈landingAngles d hd c w∧
      BijOn (f^[i.2.1*m])
        (inside hd c w ((A i.1+(i.2.2:ℝ))/(d:ℝ)^(i.2.1*m)) ((B i.1+(i.2.2:ℝ))/(d:ℝ)^(i.2.1*m)))
        (inside hd c (x i.1) (A i.1) (B i.1))
  let I := {i:ι×ℕ×ℤ//∃w,P i w}
  have hEx:∀i:I,∃w,P i.1 w:=fun i=>i.2
  choose w hw using hEx
  let U:I→ℝ:=fun i=>(A i.1.1+(i.1.2.2:ℝ))/(d:ℝ)^(i.1.2.1*m)
  let V:I→ℝ:=fun i=>(B i.1.1+(i.1.2.2:ℝ))/(d:ℝ)^(i.1.2.1*m)
  let Bads:I→Set ℂ:=fun i=>inside hd c (w i) (U i) (V i)
  have hPos:0<(d:ℝ):=by exact_mod_cast (show 0<d by omega)
  have hd1:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
  have hUVi:∀i,U i<V i:=fun i=>(div_lt_div_iff_of_pos_right (pow_pos hPos _)).2 (by linarith[hAB i.1.1])
  have hVU1:∀i,V i<U i+1:=by
    intro i
    have ee:V i-U i=(B i.1.1-A i.1.1)/(d:ℝ)^(i.1.2.1*m):=by dsimp[U,V];ring
    have hle:B i.1.1-A i.1.1<(d:ℝ)^(i.1.2.1*m):=(by linarith[hB1 i.1.1] : B i.1.1-A i.1.1<1).trans_le (one_le_pow₀ hd1)
    linarith[(div_lt_one (pow_pos hPos _)).2 hle,ee]
  have hFacts(i:I):=actual_sector_pruning_geometry hd hc (hUVi i) (hVU1 i)
      (hw i).2.1 (hw i).2.2.1 hEK
  have hTE:T=E\⋃i:I,Bads i:=by
    ext z;constructor
    · intro hz
      refine ⟨hz.1,?_⟩
      intro hUn
      obtain ⟨i,hi⟩:=mem_iUnion.mp hUn
      exact hz.2 i.1.2.1 i.1.1 ((hw i).2.2.2.mapsTo hi)
    · intro hz
      refine ⟨hz.1,?_⟩
      intro j i h
      obtain ⟨v,k,hv,hα,hβ,hzV,hBij⟩:=actual_sector_iterated_pullback_at_point hd hc
        (hAB i) (hB1 i) (hA i) (hB i) (hCrit i) (hReg i) (j*m) z h
      let J:I:=⟨(i,j,k),⟨v,hv,hα,hβ,hBij⟩⟩
      have hwv:w J=v:=tendsto_nhds_unique (hw J).2.1 hα
      apply hz.2 (mem_iUnion.mpr ⟨J,?_⟩)
      simpa only [Bads,hwv,U,V,J] using hzV
  have he':e∈E\⋃i:I,Bads i:=hTE ▸ he
  obtain ⟨hTc,hTcon,hTf⟩:=remove I E Bads e hE hEc hEf he'.1
    (fun i=>(hFacts i).1) (fun i=>(hFacts i).2.1)
    (fun i=>(hFacts i).2.2.1) (fun i=>(hFacts i).2.2.2)
    (fun i hz=>he'.2 (mem_iUnion.mpr ⟨i,hz⟩))
  change IsCompact T∧IsConnected T∧IsPreconnected Tᶜ∧MapsTo (f^[m]) T T
  refine ⟨hTE.symm ▸ hTc,hTE.symm ▸ hTcon,hTE.symm ▸ hTf,?_⟩
  intro z hz
  refine ⟨hEM hz.1,?_⟩
  intro j i h
  change f^[j*m] (f^[m] z)∈inside hd c (x i) (A i) (B i) at h
  rw[←iterate_add_apply,←Nat.succ_mul] at h
  exact hz.2 (j+1) i h

end GeneralMultibrot.ActualDLInvariantSectorPruning
