/-
Exact first exit from a true marked narrow strip in the actual plane.
All d boundary vertices belong to the true little phase. For a
filled point outside that phase, the first failed return is in a
genuine open forbidden sector, not an omitted boundary puncture.
-/
module
public import GeneralMultibrot.ActualCompleteRawStrip
public import GeneralMultibrot.ActualFixedSectorComplements
public import GeneralMultibrot.ActualSharedChildGapMark
public import GeneralMultibrot.ActualDLInvariantSectorPruning
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualFixedSectorComplements GeneralMultibrot.ActualCFreeGapPullback
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualSharedChildGapMark GeneralMultibrot.CutTopology
open GeneralMultibrot.ActualFixedPortraitTransitive
namespace GeneralMultibrot.ActualDLStripFirstExit
set_option maxHeartbeats 1800000

theorem actual_marked_strip_filled_boundary {d m:ℕ}(hd:2≤d){c y:ℂ}(hc:c∈multibrotSet d)
    {A B H:ℝ}(hH:0<H){K W:Set ℂ}(M:MarkedStrip hd c m y A B H K W):
    (closure W\W)∩filledJuliaSet d c⊆range M.x:=by
  intro z hz
  have hAll:∀j:Fin d,z∈closure (inside hd c (M.x j) (M.L j) (M.R j)):=fun j=>
    closure_mono (fun w hw=> (mem_iInter.1 (M.exact_source ▸ hw).2 j)) hz.1.1
  have hSome:∃j:Fin d,z∉inside hd c (M.x j) (M.L j) (M.R j):=by
    by_contra! h
    apply hz.1.2
    rw[M.exact_source]
    refine ⟨?_,mem_iInter.2 h⟩
    change greenPotential d c z<H/(d:ℝ)^m
    rw[greenPotential_zero_of_mem_filled hd hz.2]
    positivity
  obtain ⟨j,hj⟩:=hSome
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,M.L j)) (𝓝[>] 0) (𝓝 (M.x j)):=by
    simp only [physicalStrip_eq_angle_ray];exact (M.pair_gap j).1.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,M.R j)) (𝓝[>] 0) (𝓝 (M.x j)):=by
    simp only [physicalStrip_eq_angle_ray];exact (M.pair_gap j).1.2.1
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  have he:z∈cut hd c (M.x j) (M.L j) (M.R j):=
    (closure_comp hLine.1 _ (hAll j)).resolve_left hj
  have he':z∈filledJuliaSet d c∩cut hd c (M.x j) (M.L j) (M.R j):=⟨hz.2,he⟩
  rw[show filledJuliaSet d c∩cut hd c (M.x j) (M.L j) (M.R j)={M.x j} from hLine.2] at he'
  exact ⟨j,he'.symm⟩

/-- Every non-little filled point in the marked source truly exits
through an open complementary sector after a positive return. -/
theorem actual_marked_strip_first_exit {d n:ℕ}(hd:2≤d){c y:ℂ}(hc:c∈multibrotSet d)
    {A B H:ℝ}(hH:0<H){K W:Set ℂ}(M:MarkedStrip hd c n y A B H K W)
    (hSurv:K={z:ℂ|∀j:ℕ,((criticalIter d c)^[n])^[j] z∈closure W})
    (hMaps:MapsTo ((criticalIter d c)^[n]) W (inside hd c y A B))
    {z:ℂ}(hz:z∈W)(hzK:z∈filledJuliaSet d c)(hNo:z∉K):
    ∃r:ℕ,0<r∧∃j:Fin d,
      ((criticalIter d c)^[n])^[r] z∈inside hd c y A B∧
      ((criticalIter d c)^[n])^[r] z∈outside hd c (M.x j) (M.L j) (M.R j):=by
  classical
  let F:=(criticalIter d c)^[n]
  have hGlob:MapsTo (criticalIter d c) (filledJuliaSet d c) (filledJuliaSet d c):=
    fun w hw=>by rwa[←preimage_filledJuliaSet hd c] at hw
  have hFill:∀r:ℕ,F^[r] z∈filledJuliaSet d c:=fun r=>(hGlob.iterate n |>.iterate r) hzK
  have hEx:∃r:ℕ,F^[r] z∉closure W:=by
    by_contra! h
    exact hNo (hSurv.symm ▸ h)
  let r:=Nat.find hEx
  have hr:F^[r] z∉closure W:=Nat.find_spec hEx
  have hPrev:∀i<r,F^[i] z∈closure W:=fun i hi=>not_not.1 (Nat.find_min hEx hi)
  have hr0:0<r:=by
    by_contra! h
    have he:r=0:=by omega
    rw[he,iterate_zero,id_eq] at hr
    exact hr (subset_closure hz)
  have hBack:∀i<r,F^[i] z∈K→z∈K:=by
    intro i hi hK
    rw[hSurv] at hK ⊢
    intro j
    by_cases hj:j<r
    · exact hPrev j hj
    · have hji:i≤j:=by omega
      have he:F^[j] z=F^[j-i] (F^[i] z):=by rw[←iterate_add_apply,Nat.sub_add_cancel hji]
      rw[he]
      exact hK (j-i)
  have hOpen:∀i<r,F^[i] z∈W:=by
    intro i hi
    by_contra h
    have hB:=actual_marked_strip_filled_boundary hd hc hH M
      ⟨⟨hPrev i hi,h⟩,hFill i⟩
    have hSub:range M.x⊆K:=fun w hw=>by rw[M.filled_fiber] at hw;exact hw.1
    exact hNo (hBack i hi (hSub hB))
  have hS:F^[r] z∈inside hd c y A B:=by
    have h:=hMaps (hOpen (r-1) (by omega))
    change F (F^[r-1] z)∈inside hd c y A B at h
    rw[←iterate_succ_apply' F (r-1) z,show (r-1).succ=r by omega] at h
    exact h
  have hSome:∃j:Fin d,F^[r] z∉inside hd c (M.x j) (M.L j) (M.R j):=by
    by_contra! h
    apply hr
    apply subset_closure
    rw[M.exact_source]
    refine ⟨?_,mem_iInter.2 h⟩
    change greenPotential d c (F^[r] z)<H/(d:ℝ)^n
    rw[greenPotential_zero_of_mem_filled hd (hFill r)]
    positivity
  obtain ⟨j,hj⟩:=hSome
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,M.L j)) (𝓝[>] 0) (𝓝 (M.x j)):=by
    simp only [physicalStrip_eq_angle_ray];exact (M.pair_gap j).1.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,M.R j)) (𝓝[>] 0) (𝓝 (M.x j)):=by
    simp only [physicalStrip_eq_angle_ray];exact (M.pair_gap j).1.2.1
  have hLine:=actual_closed_pair_line hd hc hAL hBL
  have hCut:F^[r] z∉cut hd c (M.x j) (M.L j) (M.R j):=by
    intro he
    have hh:F^[r] z∈filledJuliaSet d c∩cut hd c (M.x j) (M.L j) (M.R j):=⟨hFill r,he⟩
    rw[show filledJuliaSet d c∩cut hd c (M.x j) (M.L j) (M.R j)={M.x j} from hLine.2] at hh
    have hIn:M.x j∈range M.x:=mem_range_self j
    rw[M.boundary_fiber] at hIn
    exact hr (hh.symm ▸ hIn.1)
  obtain ⟨_,_,_,hCov,_,_⟩:=dynamical_ray_pair_two_components hd hc (M.pair_gap j).1.2.2.1
    (M.pair_gap j).2 hAL hBL
  have hBoth:F^[r] z∈inside hd c (M.x j) (M.L j) (M.R j)∪outside hd c (M.x j) (M.L j) (M.R j):=
    hCov.symm ▸ hCut
  exact ⟨r,hr0,j,hS,hBoth.resolve_left hj⟩

/-- The reserved boundary vertex pair of the actual critical phase
is the true characteristic pair, and every other excluded side is
contained in the characteristic sector, not in the outer complement. -/
theorem actual_nonreserved_excluded_sectors_inside {d n:ℕ}(hd:2≤d){c y:ℂ}(hc:c∈multibrotSet d)
    {A B H:ℝ}{K W:Set ℂ}(M:MarkedStrip hd c n y A B H K W)
    (hAB:NextGap (landingAngles d hd c y) A B)(hB1:B<A+1)
    {j₀:Fin d}(hj₀:M.x j₀=y)(hNe:(K\{y}).Nonempty)
    (hKpart:K\{y}⊆inside hd c y A B):
    inside hd c (M.x j₀) (M.L j₀) (M.R j₀)=inside hd c y A B∧
      ∀j:Fin d, (j≠j₀) → outside hd c (M.x j) (M.L j) (M.R j)⊆inside hd c y A B:=by
  have hGap0:NextGap (landingAngles d hd c (M.x j₀)) (M.L j₀) (M.R j₀):=(M.pair_gap j₀).1
  have hGap:NextGap (landingAngles d hd c y) (M.L j₀) (M.R j₀):=by simpa only [hj₀] using hGap0
  obtain ⟨z,hz⟩:=hNe
  have hzIn':z∈inside hd c (M.x j₀) (M.L j₀) (M.R j₀):=M.puncture_inward j₀ (by rw[hj₀];exact hz)
  have hzIn:z∈inside hd c y (M.L j₀) (M.R j₀):=by simpa only [hj₀] using hzIn'
  have hEq:inside hd c (M.x j₀) (M.L j₀) (M.R j₀)=inside hd c y A B:=by
    rw[hj₀]
    exact actual_shared_adjacent_gap_sectors_equal hd hc hGap (M.pair_gap j₀).2 hAB hB1 ⟨z,hzIn,hKpart hz⟩
  have hComp:outside hd c (M.x j₀) (M.L j₀) (M.R j₀)
      =(closure (inside hd c y A B))ᶜ:=by
    have h:=opposite_sector_compl_closure hd hc (M.pair_gap j₀).1.2.2.1 (M.pair_gap j₀).2
      (M.pair_gap j₀).1.1 (M.pair_gap j₀).1.2.1
    rw[opposite_sector_eq] at h
    change outside hd c (M.x j₀) (M.L j₀) (M.R j₀)=(closure (inside hd c (M.x j₀) (M.L j₀) (M.R j₀)))ᶜ at h
    rw[hEq] at h
    exact h
  have hOp:=opposite_sector_compl_closure hd hc hAB.2.2.1 hB1 hAB.1 hAB.2.1
  have hA1:A+1∈landingAngles d hd c y:=by simpa using landingAngles_add_int hAB.1 1
  have hSwap:=opposite_sector_compl_closure hd hc hB1 (show A+1<B+1 by linarith [hAB.2.2.1]) hAB.2.1 hA1
  have hShift:gapSector hd c y (A+1) (B+1)=gapSector hd c y A B:=by simpa only [Int.cast_one] using gapSector_int_shift hd c y A B 1
  rw[hShift] at hSwap
  have hOpp:inside hd c y A B=(closure (outside hd c (M.x j₀) (M.L j₀) (M.R j₀)))ᶜ:=by
    rw[hComp]
    change gapSector hd c y A B=(closure (closure (gapSector hd c y A B))ᶜ)ᶜ
    rw[←hOp]
    exact hSwap
  refine ⟨hEq,?_⟩
  intro j hj z hz
  have hAL:Tendsto (fun t=>physicalStrip hd c (t,M.L j)) (𝓝[>] 0) (𝓝 (M.x j)):=by
    simp only [physicalStrip_eq_angle_ray];exact (M.pair_gap j).1.1
  have hBL:Tendsto (fun t=>physicalStrip hd c (t,M.R j)) (𝓝[>] 0) (𝓝 (M.x j)):=by
    simp only [physicalStrip_eq_angle_ray];exact (M.pair_gap j).1.2.1
  have hOpen: IsOpen (outside hd c (M.x j) (M.L j) (M.R j)):=
    (dynamical_ray_pair_two_components hd hc (M.pair_gap j).1.2.2.1 (M.pair_gap j).2 hAL hBL).2.1
  rw[hOpp]
  intro hCl
  obtain ⟨w,hw,hw'⟩:=mem_closure_iff.1 hCl _ hOpen hz
  exact disjoint_left.1 (M.disjoint_excluded hj) hw hw'

end GeneralMultibrot.ActualDLStripFirstExit
