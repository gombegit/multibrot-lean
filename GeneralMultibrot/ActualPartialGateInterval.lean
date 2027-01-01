/-
Private general-degree Multibrot. Actual angular gate of the chosen
partial inverse source, with endpoint rays exactly true inverse old
marks and no further inverse old marks in its interior. Height caps
are handled explicitly; the gate interval itself is independent of
the harmless equipotential rescaling.
-/
module
public import GeneralMultibrot.ActualGateRawIntersection
public import GeneralMultibrot.ActualGlobalGateExhaustion

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOldStarCells
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualOldCriticalGate
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.ActualGlobalGateCount
open GeneralMultibrot.ActualGlobalGateExhaustion GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualTubeSheetSelection
noncomputable section
namespace GeneralMultibrot.ActualPartialGateInterval
set_option maxHeartbeats 2000000

/-- Exact inward phase lift of a positive point of a genuine ray-pair
sector. -/
theorem actual_inside_positive_angle_normalization {d:ℕ} (hd:2≤d) {c y:ℂ}
    (hc:c∈multibrotSet d) {A B t θ:ℝ} (hAB:A<B) (hB1:B<A+1)
    (hA:A∈landingAngles d hd c y) (hB:B∈landingAngles d hd c y) (ht:0<t)
    (hz:physicalStrip hd c (t,θ)∈inside hd c y A B) :
    ∃k:ℤ,θ∈Ioo (A+k) (B+k) := by
  have hAL:Tendsto (fun s=>physicalStrip hd c (s,A)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hA
  have hBL:Tendsto (fun s=>physicalStrip hd c (s,B)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hB
  obtain ⟨_,_,hDis,_,_,hOpp⟩:=dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL
  have hG:0<greenPotential d c (physicalStrip hd c (t,θ)):=by rwa [physicalStrip_green hd hc ht]
  have hNo:physicalStrip hd c (t,θ)∉actualClosedRay hd c A y∪actualClosedRay hd c B y:=connectedComponentIn_subset _ _ hz
  obtain h|h:=exterior_point_on_one_side hd hc hAB hB1 hAL hBL hG hNo
  · obtain ⟨⟨s,a⟩,⟨hs,ha⟩,he⟩:=h
    obtain ⟨_,k,hEq⟩:=(physicalStrip_fibers hd hc hs ht).1 he
    exact ⟨k,by change θ=a+k at hEq;rw [hEq];exact ⟨by linarith [ha.1],by linarith [ha.2]⟩⟩
  · exact (disjoint_left.1 hDis hz (hOpp h)).elim

/-- Genuine complete interval of inverse old marks in the chosen
partial-preimage raw source, and containment in its given old gate.
The selected interval is recovered directly from the exact angle
power of one exterior point in the raw source. -/
theorem actual_partial_gate_interval_inside_old {d m:ℕ} (hd:2≤d) {c y a:ℂ}
    (hc:c∈multibrotSet d) {A B H:ℝ} (hH:0<H)
    {X Ω W:Set ℂ} (hTarget:NextGap (oldAngles hd c X) A B) (hB1:B<A+1)
    (hA:A∈landingAngles d hd c y) (hB:B∈landingAngles d hd c y)
    (hW:W=connectedComponentIn (((criticalIter d c)^[m]) ⁻¹' sectorBelow hd c A B H y) a)
    (hSub:W⊆Ω) (hAvoid:Disjoint (oldCuts d hd c X) Ω)
    {A0 B0:ℝ} (hOldA:A0∈oldAngles hd c X) (hOldB:B0∈oldAngles hd c X)
    {t θ:ℝ} (ht:0<t) (htH:t<H/(d:ℝ)^m) (hθ:θ∈Ioo A0 B0)
    (hz:physicalStrip hd c (t,θ)∈W) :
    ∃P Q:ℝ,A0≤P∧Q≤B0∧Q<P+1∧
      NextGap {s:ℝ|(d:ℝ)^m*s∈oldAngles hd c X} P Q∧
      physicalStrip hd c '' (Ioo 0 (H/(d:ℝ)^m)×ˢIoo P Q)⊆W := by
  let f:=criticalIter d c
  let D:ℝ:=(d:ℝ)^m
  have hD:0<D:=by dsimp [D];positivity
  have hD1:1≤D:=by dsimp [D];exact one_le_pow₀ (by exact_mod_cast (show 1≤d by omega))
  have hAB:=hTarget.2.2.1
  have hMap:MapsTo (f^[m]) W (sectorBelow hd c A B H y):=by rw [hW];exact connectedComponentIn_subset _ _
  have hForward:physicalStrip hd c (D*t,D*θ)∈inside hd c y A B:=by
    have e:=hMap hz
    rw [physicalStrip_iterate hd hc ht] at e
    exact e.1
  obtain ⟨k,hk⟩:=actual_inside_positive_angle_normalization hd hc hAB hB1 hA hB (mul_pos hD ht) hForward
  let P:ℝ:=(A+k)/D
  let Q:ℝ:=(B+k)/D
  have hP:P*D=A+k:=by dsimp [P];field_simp
  have hQ:Q*D=B+k:=by dsimp [Q];field_simp
  have hPθ:P<θ:= (div_lt_iff₀ hD).2 (by linarith [hk.1])
  have hθQ:θ<Q:= (lt_div_iff₀ hD).2 (by linarith [hk.2])
  have hPQ:P<Q:=hPθ.trans hθQ
  have hQ1:Q<P+1:=by
    by_contra! he
    have e:=mul_le_mul_of_nonneg_right he hD.le
    rw [add_mul,one_mul,hP,hQ] at e
    linarith
  have hTargetShift:NextGap (oldAngles hd c X) (A+k) (B+k):=
    nextGap_shift (fun s hs j=>old_angles_shift hd c X hs j) hTarget k
  have hPulled:NextGap {s:ℝ|D*s∈oldAngles hd c X} P Q:=by
    refine ⟨?_,?_,hPQ,hQ1.le,?_⟩
    · change D*P∈oldAngles hd c X
      rw [mul_comm,hP];exact hTargetShift.1
    · change D*Q∈oldAngles hd c X
      rw [mul_comm,hQ];exact hTargetShift.2.1
    · intro s hs hIn
      change D*s∈oldAngles hd c X at hs
      have hLo:=mul_lt_mul_of_pos_left hIn.1 hD
      have hHi:=mul_lt_mul_of_pos_left hIn.2 hD
      rw [mul_comm D P,hP] at hLo
      rw [mul_comm D Q,hQ] at hHi
      exact hTargetShift.2.2.2.2 _ hs ⟨hLo,hHi⟩
  let R:=physicalStrip hd c '' (Ioo 0 (H/D)×ˢIoo P Q)
  have hRpre:IsPreconnected R:=(isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    ((continuousOn_physicalStrip hd hc).mono fun _ h=>h.1.1)
  have hWmem:physicalStrip hd c (t,θ)∈R:=⟨(t,θ),⟨⟨ht,htH⟩,⟨hPθ,hθQ⟩⟩,rfl⟩
  have hRpreim:R⊆(f^[m]) ⁻¹' sectorBelow hd c A B H y:=by
    rintro _ ⟨⟨s,u⟩,⟨hs,hu⟩,rfl⟩
    change f^[m] (physicalStrip hd c (s,u))∈sectorBelow hd c A B H y
    rw [physicalStrip_iterate hd hc hs.1]
    have hLo:=mul_lt_mul_of_pos_left hu.1 hD
    have hHi:=mul_lt_mul_of_pos_left hu.2 hD
    rw [mul_comm D P,hP] at hLo
    rw [mul_comm D Q,hQ] at hHi
    have hAngle:D*u-k∈Ioo A B:=⟨by linarith,by linarith⟩
    have hTurn:physicalStrip hd c (D*s,D*u)=physicalStrip hd c (D*s,D*u-k):=by
      have e:=physical_turn hd c (D*s) (D*u-k) k
      rw [show D*u-(k:ℝ)+k=D*u by ring] at e
      exact e
    rw [hTurn]
    have hAL:Tendsto (fun t=>physicalStrip hd c (t,A)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hA
    have hBL:Tendsto (fun t=>physicalStrip hd c (t,B)) (𝓝[>] 0) (𝓝 y):=by simp only [physicalStrip_eq_angle_ray];exact hB
    have hIn:physicalStrip hd c (D*s,D*u-k)∈inside hd c y A B:=
      (dynamical_ray_pair_two_components hd hc hAB hB1 hAL hBL).2.2.2.2.1
        ⟨(D*s,D*u-k),⟨mul_pos hD hs.1,hAngle⟩,rfl⟩
    refine ⟨hIn,?_⟩
    change greenPotential d c (physicalStrip hd c (D*s,D*u-k))<H
    rw [physicalStrip_green hd hc (mul_pos hD hs.1),mul_comm D s]
    exact (lt_div_iff₀ hD).1 hs.2
  have hR: R⊆W:=by
    have e:W=connectedComponentIn ((f^[m]) ⁻¹' sectorBelow hd c A B H y) (physicalStrip hd c (t,θ)):=by
      rw [hW];exact connectedComponentIn_eq (hW ▸ hz)
    rw [e];exact hRpre.subset_connectedComponentIn hWmem hRpreim
  have hNoOld {s:ℝ} (hs:s∈oldAngles hd c X) (hs':P<s∧s<Q):False:=by
    have hzW:physicalStrip hd c (t,s)∈W:=hR ⟨(t,s),⟨⟨ht,htH⟩,hs'⟩,rfl⟩
    exact disjoint_left.1 hAvoid ((actual_old_cut_phase_iff hd hc ht).2 hs) (hSub hzW)
  have hOldLo:A0≤P:=by
    by_contra! he
    exact hNoOld hOldA ⟨he,hθ.1.trans hθQ⟩
  have hOldHi:Q≤B0:=by
    by_contra! he
    exact hNoOld hOldB ⟨hPθ.trans hθ.2,he⟩
  exact ⟨P,Q,hOldLo,hOldHi,hQ1,hPulled,hR⟩

end GeneralMultibrot.ActualPartialGateInterval
