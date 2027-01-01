/-
Private general-degree Multibrot. S4's actual selected fine island
peripheral degree, not the total degree of a coarse return chart.
All compact-source regular fiber counts and phase rotations are
derived from the true Phase A next-flower family. Genuine filled
analytic coordinates transfer this exact count to the canonical
ordinary peripheral strip and its local marked inverse branches.
-/
module
public import GeneralMultibrot.ActualPhaseAFinePeriodicDegree
public import GeneralMultibrot.ActualFineReturnPeripheralDegree
public import GeneralMultibrot.RepellingAccessibility

@[expose] public section
open Set Filter Topology Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseARelativeAttachment
open GeneralMultibrot.ActualPhaseAFlowerGrowth GeneralMultibrot.ActualPhaseAFlowerAnnulus
open GeneralMultibrot.ActualPhaseAFinePeriodicDegree GeneralMultibrot.ActualFineIslandComponentChain
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualFineReturnPeripheralDegree
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.ActualFilledFineObstacles
open GeneralMultibrot.PolynomialCovering GeneralMultibrot.RepellingAccessibility GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualShortestPortraitSector
noncomputable section
namespace GeneralMultibrot.ActualPhaseAFineLocalPeripheral
set_option maxHeartbeats 2300000

/-- A true global Julia frontier mark remains approachable from the
filled fine complement; the ambient sewing homeomorphism can be
nonconformal away from the physical cap. -/
theorem actual_cap_frontier_approach {D K Z:Set ℂ}{H:ℂ≃ₜℂ}{a:ℂ}
    (hD:IsOpen D)(ha:H a∈D)(hFr:a∈frontier K)(hZ:Z⊆H '' K):H a∈closure (D\Z):=by
  rw [frontier_eq_closure_inter_closure] at hFr
  refine mem_closure_iff_nhds.2 ?_
  intro O hO
  have hV:H ⁻¹'(O∩D)∈𝓝 a:=H.continuous.continuousAt.preimage_mem_nhds
    (inter_mem hO (hD.mem_nhds ha))
  obtain ⟨z,hz,hzc⟩:=mem_closure_iff_nhds.1 hFr.2 _ hV
  refine ⟨H z,hz.1,⟨hz.2,?_⟩⟩
  intro hzZ
  obtain ⟨w,hw,he⟩:=hZ hzZ
  exact hzc (H.injective he ▸ hw)

/-- Genuine p-calendar critical counts give exact local selected fine
hole degree d^s. The physical regular mark and its approach from the
fine complement are derived, never imposed as geometric hypotheses. -/
theorem actual_state_fine_local_peripheral_degree {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H:ℝ}(hH:0<H){X:Set ℂ}
    (Lold:LittleReturn d c p)(Lnew:LittleReturn d c (p*q))(O:ReturnGeom Lold)(Gr:ReturnGeom Lnew)
    (St:CellSystem hd c H Lold X)(N:CellSystem hd c H Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)(s:ℕ)(i:Fin p){x:ℂ}(hx:x∈actualFlower Lnew i)
    {Y₀ Y₀' K₀ K₀':Set ℂ}(A:FilledEnd Y₀ K₀)(B:FilledEnd Y₀' K₀')
    (hCV:Disjoint Y₀' (criticalValueSet d c (s*p)))
    {G:ℂ→ℂ}(GM:MapsTo G A.D B.D)(hG:DifferentiableOn ℂ G A.D)(hProp:IsProperMap GM.restrict)
    (hGcap:MapsTo G A.C B.C)(hGann:MapsTo G (A.D\A.C) (B.D\B.C))
    (hRel:∀z∈A.D,B.Q (G z)=((criticalIter d c)^[s*p]) (A.Q z))
    {Z:Set ℂ}(hZ:IsClosed Z)(hZY:∀w∈B.D\Z,B.Q w∉criticalValueSet d c (s*p))
    (hZglob:Z⊆B.H '' filledJuliaSet d c)
    (hKf:connectedComponentIn (((criticalIter d c)^[s*p]) ⁻¹'actualFlower Lnew i) x⊆K₀)
    (hKf':actualFlower Lnew i⊆K₀')
    {P Q θ θ':ℂ→ℂ}{h k:ℝ}
    (S₁:UniversalEnd (A.D∩G ⁻¹'(B.D\Z))
      (𝓝ˢ (A.H '' connectedComponentIn (((criticalIter d c)^[s*p]) ⁻¹'actualFlower Lnew i) x)) θ P h)
    (S₂:UniversalEnd (B.D\Z) (𝓝ˢ (B.H '' actualFlower Lnew i)) θ' Q k):
    ∃ e:ℤ,0<e∧e.toNat=d^s∧
      ∃T R:ℂ→ℂ,DifferentiableOn ℂ T (S h)∧DifferentiableOn ℂ R (S k)∧
      MapsTo T (S h) (S k)∧MapsTo R (S k) (S h)∧(∀z∈S h,Q (T z)=G (P z))∧
      (∀z∈S k,G (P (R z))=Q z)∧(∀z∈S h,R (T z)=z)∧(∀z∈S k,T (R z)=z)∧
      (∀z∈S h,T (z+1)=T z+e)∧(∀η>0,∃δ>0,∀z∈S h,z.im<δ→(T z).im<η)∧
      ∀η>0,∃δ>0,∀z∈S k,z.im<δ→(R z).im<η:=by
  classical
  let f:=criticalIter d c
  let F:=f^[s*p]
  let K':=actualFlower Lnew i
  let K:=connectedComponentIn (F ⁻¹'K') x
  have hData:=actual_state_next_flowers hd hq hc hy hH Lold Lnew O Gr St N hSub i
  have hFull:=actual_state_next_flower_full hd hq hc hy Lold Lnew O Gr St N hSub i
  have hFx:F x∈K':=by
    have h:((f^[p])^[s]) x∈K':=(hData.2.2.2.2.2.1.iterate s) hx
    rw [←iterate_mul,Nat.mul_comm p s] at h
    exact h
  obtain ⟨hKc,hConn,hFullK⟩:=actual_inverse_component_compact_full hd c hData.1 hFull.1 hFx
  have hFy:MapsTo F K K':=fun z hz=>(connectedComponentIn_subset (F ⁻¹'K') x) hz
  let a:=f^[i.val] N.y
  have ha:a∈K':=hData.2.2.1
  obtain ⟨hPer,_⟩:=actual_next_state_anchor hd hq hy Lold Lnew St N
  have hPa:ExactPeriodicPoint d c a p:=exact_periodic_shift hPer i.val
  have hNo:∀k:ℕ,criticalOrbit d c k≠a:=critical_orbit_cannot_meet_preperiodic hc (m:=0) hPa.1
    (by simpa [orbitPoint] using hPa.periodic.2)
  have hReg:a∉criticalValueSet d c (s*p):=not_mem_criticalValueSet_iff.2 fun k _ _=>(hNo k).symm
  have hFr:a∈frontier (filledJuliaSet d c):=repelling_point_frontier hd hPa.1 hPa.periodic.2 (hc.2.1 _ _ hPa.periodic)
  have hApproach:B.H a∈closure (B.D\Z):=actual_cap_frontier_approach B.Dopen
    (B.CD (B.HC ▸ mem_image_of_mem B.H (hKf' ha))) hFr hZglob
  obtain ⟨e,he,hDegree,R⟩:=actual_fine_return_local_deck_degree hd c A B hCV GM hG hProp hGcap hGann hRel
    hKf hKf' hKc hFy hZ hZY S₁ S₂ ha hReg hApproach
  have hExact:=actual_state_periodic_fine_island_degree hd hq hc hy hH Lold Lnew O Gr St N hSub s i hx
  exact ⟨e,he,hDegree.trans hExact,R⟩


/-- Exact full-cycle deletion, not a selected fake obstacle: all positive
postcritical values are in the actual complete next child cycle, and
its exact physical cap inverse gives the genuine fine complement. -/
theorem actual_state_deleted_cycle_local_peripheral_degree {d p q:ℕ}(hd:2≤d)(hq:2≤q){c y:ℂ}
    (hc:c∈RepellingInfinite d)(hy:ExactPeriodicPoint d c y p){H:ℝ}(hH:0<H){X:Set ℂ}
    (Lold:LittleReturn d c p)(Lnew:LittleReturn d c (p*q))(O:ReturnGeom Lold)(Gr:ReturnGeom Lnew)
    (St:CellSystem hd c H Lold X)(N:CellSystem hd c H Lnew (X∪range (fun i:Fin p=>(criticalIter d c)^[i.val] y)))
    (hSub:littleFill Lnew⊆littleFill Lold)(s:ℕ)(i:Fin p){x:ℂ}(hx:x∈actualFlower Lnew i)
    {Y₀ Y₀' K₀ K₀':Set ℂ}(A:FilledEnd Y₀ K₀)(B:FilledEnd Y₀' K₀')
    (hAway:Disjoint Y₀' (littleCycle Lnew))
    {G:ℂ→ℂ}(GM:MapsTo G A.D B.D)(hG:DifferentiableOn ℂ G A.D)(hProp:IsProperMap GM.restrict)
    (hGcap:MapsTo G A.C B.C)(hGann:MapsTo G (A.D\A.C) (B.D\B.C))
    (hRel:∀z∈A.D,B.Q (G z)=((criticalIter d c)^[s*p]) (A.Q z))
    (hKf:connectedComponentIn (((criticalIter d c)^[s*p]) ⁻¹'actualFlower Lnew i) x⊆K₀)
    (hKf':actualFlower Lnew i⊆K₀')
    {P Q θ θ':ℂ→ℂ}{h k:ℝ}
    (S₁:UniversalEnd (A.D∩G ⁻¹'(B.D\(B.H '' (K₀'∩littleCycle Lnew))))
      (𝓝ˢ (A.H '' connectedComponentIn (((criticalIter d c)^[s*p]) ⁻¹'actualFlower Lnew i) x)) θ P h)
    (S₂:UniversalEnd (B.D\(B.H '' (K₀'∩littleCycle Lnew))) (𝓝ˢ (B.H '' actualFlower Lnew i)) θ' Q k):
    ∃ e:ℤ,0<e∧e.toNat=d^s∧
      ∃T R:ℂ→ℂ,DifferentiableOn ℂ T (S h)∧DifferentiableOn ℂ R (S k)∧
      MapsTo T (S h) (S k)∧MapsTo R (S k) (S h)∧(∀z∈S h,Q (T z)=G (P z))∧
      (∀z∈S k,G (P (R z))=Q z)∧(∀z∈S h,R (T z)=z)∧(∀z∈S k,T (R z)=z)∧
      (∀z∈S h,T (z+1)=T z+e)∧(∀η>0,∃δ>0,∀z∈S h,z.im<δ→(T z).im<η)∧
      ∀η>0,∃δ>0,∀z∈S k,z.im<δ→(R z).im<η :=by
  classical
  let Z:=B.H '' (K₀'∩littleCycle Lnew)
  have hpq:0<p*q:=Nat.mul_pos hy.1 (by omega)
  have hCVsub:=critical_values_in_actual_child_cycle hpq Lnew Gr.zero (s*p)
  have hCV:Disjoint Y₀' (criticalValueSet d c (s*p)):=hAway.mono_right hCVsub
  have hKc:IsCompact K₀':=by
    have e:B.H.symm '' B.C=K₀':=by
      rw [←B.HC,image_image]
      simp
    rw [←e];exact B.Ccompact.image B.H.symm.continuous
  have hZ:IsClosed Z:=((hKc.inter_right (littleCycle_compact Lnew).isClosed).image B.H.continuous).isClosed
  have hExact:B.D∩B.Q ⁻¹'littleCycle Lnew=Z:=exact_fine_obstacle_in_filled_chart B.CD B.HC
    (fun z hz=>B.QH (B.KV hz)) B.exterior hAway
  have hZY:∀w∈B.D\Z,B.Q w∉criticalValueSet d c (s*p):=by
    intro w hw hcv
    exact hw.2 (hExact ▸ (show w∈B.D∩B.Q ⁻¹'littleCycle Lnew from ⟨hw.1,hCVsub hcv⟩))
  have hZglob:Z⊆B.H '' filledJuliaSet d c:=image_mono (fun _ hz=>littleCycle_subset_filled hpq Lnew hz.2)
  exact actual_state_fine_local_peripheral_degree hd hq hc hy hH Lold Lnew O Gr St N hSub s i hx A B hCV GM hG hProp hGcap hGann hRel
    hZ hZY hZglob hKf hKf' S₁ S₂

end GeneralMultibrot.ActualPhaseAFineLocalPeripheral
