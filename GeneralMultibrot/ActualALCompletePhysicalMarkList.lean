/- Complete actual ordinary mark list for any genuine finite
physical marked flower/island system, including exact positive
size, real integer translates and bound from the number of
actual full landed ray pairs. No assumed equality of projected
ordinary marks and no LC. -/
module
public import GeneralMultibrot.CanonicalActualFiniteRayMarks
public import GeneralMultibrot.ActualFineLocalRayCount

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualFineLocalRayCount GeneralMultibrot.ActualFineIslandMarkCensus
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualMarkedPreimageIsolation GeneralMultibrot.PrimitiveMarkedContacts
noncomputable section
namespace GeneralMultibrot.ActualALCompletePhysicalMarkList
set_option maxHeartbeats 1800000

theorem actual_AL_complete_ordinary_mark_lists {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {ι:Type*}{K M:ι→Set ℂ}{φ θ P:ι→ℂ→ℂ}{h:ι→ℝ}
    (E:∀i,ExteriorPair (K i) (φ i) (θ i))
    (R:∀i,ReflectedOrdinaryEnd (θ i) (P i) (h i))
    (hK:∀i,IsCompact (K i))(hKF:∀i,K i⊆filledJuliaSet d c)(hMK:∀i,M i⊆K i)
    (hRay:∀i,(actualRayLandingPairs hd c (M i)).Finite)(hRayN:∀i,(actualRayLandingPairs hd c (M i)).Nonempty)
    {b:ℕ}(hBound:∀i,(actualRayLandingPairs hd c (M i)).ncard≤b):
    ∃num:ι→ℕ,∃r:ι→ℕ→ℝ,
      (∀i,0<num i)∧(∀i,num i≤b)∧(∀(i:ι)(j:ℕ),j<num i → r i j<r i (j+1))∧
      (∀i,r i (num i)=r i 0+1)∧
      (∀(i:ι)(x:ℝ),x∈actualRealRayMarks hd c (M i) (R i)↔∃j:Fin (num i),∃k:ℤ,x=r i j+k)∧
      ∀(i:ι)(x:ℝ),x∉actualRealRayMarks hd c (M i) (R i)→∃j:Fin (num i),∃k:ℤ,x∈Ioo (r i j+k) (r i (j+1)+k):=by
  have hOne(i:ι):∃m:ℕ,∃s:ℕ→ℝ,0<m∧m≤b∧(∀j<m,s j<s (j+1))∧s m=s 0+1∧
      (∀x:ℝ,x∈actualRealRayMarks hd c (M i) (R i)↔∃j:Fin m,∃k:ℤ,x=s j+k)∧
      ∀x:ℝ,x∉actualRealRayMarks hd c (M i) (R i)→∃j:Fin m,∃k:ℤ,x∈Ioo (s j+k) (s (j+1)+k):=by
    obtain ⟨C,hCF,hCN,hNorm,hCard,hMarks⟩:=actual_finite_ordinary_ray_mark_circle hd hc (E i) (hK i) (hKF i) (hMK i) (R i) (hRay i) (hRayN i)
    obtain ⟨m,hm,hmPos,s,hs,hPer,hCover,hSide⟩:=actual_sorted_real_marks hd (R i) hCF hCN hNorm hMarks
    exact ⟨m,s,hmPos,hm.symm ▸ hCard.trans (hBound i),hs,hPer,hCover,hSide⟩
  choose num r hNum hB hLt hPer hMarks hSide using hOne
  exact ⟨num,r,hNum,hB,hLt,hPer,hMarks,hSide⟩

/-- Exact full local mark/ray bound in the actual time-one fine
component, before any global period return. -/
theorem actual_AL_one_step_component_mark_card {d p q:ℕ}(hd:2≤d){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){K A:Set ℂ}
    (hK:IsCompact K)(hConn:IsPreconnected K)(hyK:y∈K)
    (hA:A.Nonempty)(hMap:MapsTo (criticalIter d c) A K)
    (hComponent:∀z∈A,connectedComponentIn ((criticalIter d c)⁻¹'K) z=A)
    (hQ:(GeneralMultibrot.ActualOldStarMarks.phases d hd c y).ncard=q)
    (hyc:y≠c):
    let M:={z∈A|criticalIter d c z=y}
    M.Finite∧M.Nonempty∧(actualRayLandingPairs hd c M).Finite∧
      (actualRayLandingPairs hd c M).Nonempty∧(actualRayLandingPairs hd c M).ncard≤d*q:=by
  intro M
  obtain ⟨z,hz⟩:=hA
  have h:=actual_fine_mark_landing_pairs_finite_nonempty (t:=1) hd hc hy hK hConn
    (show ((criticalIter d c)^[1]) z∈K by rw[iterate_one];exact hMap hz) hyK
  simp only[iterate_one,hComponent z hz] at h
  have hCard:=actual_regular_inverse_ray_pairs_card (t:=1) hd hc hy (M:=M)
    (fun z hz=>by rw[iterate_one];exact hz.2)
  have hFib:({z:ℂ|criticalIter d c z=y}:Set ℂ).ncard=d:=by
    rw[←Nat.card_coe_set_eq]
    exact GeneralMultibrot.PolynomialCovering.criticalIter_fiber_natCard d (by omega) c y hyc
  have hFibFin:({z:ℂ|criticalIter d c z=y}:Set ℂ).Finite:=by
    simpa only[iterate_one,preimage_singleton] using actual_iterate_finite_fiber hd c 1 y
  have hM:M.ncard≤d:=by
    rw[←hFib]
    exact Set.ncard_le_ncard (fun z hz=>hz.2) hFibFin
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,by rw[hCard,hQ];exact Nat.mul_le_mul_right q hM⟩

end GeneralMultibrot.ActualALCompletePhysicalMarkList
