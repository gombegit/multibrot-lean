/- Genuine closed phase coordinate system for an actual unicritical
Fatou cycle. Each noncritical phase is pulled back by its actual
conformal remaining return, so orbit coordinates retain their exact
values; no mark-separation geometry is assumed. -/
module
public import GeneralMultibrot.ActualStageCGeometry
public import GeneralMultibrot.ActualCriticalPrefixBasinMotion
public import GeneralMultibrot.ParabolicCriticalBasin
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.FatouComponentCover GeneralMultibrot.ParabolicCriticalBasin
open GeneralMultibrot.CenterBasinChart
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1800000

def criticalPhase (d:ℕ)(c:ℂ)(i:ℕ):Set ℂ:=fatouComponent d c (orbitPoint d c 0 i)

lemma criticalPhase_zero (d:ℕ)(c:ℂ):criticalPhase d c 0=fatouComponent d c 0:=rfl

lemma criticalPhase_open (d:ℕ)(c:ℂ)(i:ℕ):IsOpen (criticalPhase d c i):=fatouComponent_isOpen _ _ _
lemma criticalPhase_bounded {d:ℕ}(hd:2≤d)(c:ℂ)(i:ℕ):Bornology.IsBounded (criticalPhase d c i):=
  (isCompact_filledJuliaSet hd _).isBounded.subset ((connectedComponentIn_subset _ _).trans interior_subset)

lemma criticalOrbit_interior_iter {d:ℕ}(hd:2≤d){c:ℂ}(h0:(0:ℂ)∈interior (filledJuliaSet d c))(i:ℕ):
    orbitPoint d c 0 i∈interior (filledJuliaSet d c):=by
  induction i with
  | zero=>exact h0
  | succ i ih =>
    rw [orbitPoint_succ]
    change criticalIter d c (orbitPoint d c 0 i)∈interior (filledJuliaSet d c)
    have he:=preimage_interior_filled hd c
    rw [←he] at ih
    exact ih

lemma criticalPhase_image_iter {d:ℕ}(hd:2≤d){c:ℂ}(h0:(0:ℂ)∈interior (filledJuliaSet d c))(i j:ℕ):
    (criticalIter d c)^[j] '' criticalPhase d c i=criticalPhase d c (j+i):=by
  rw [criticalPhase,iterate_image_fatouComponent hd (criticalOrbit_interior_iter hd h0 i) j]
  change fatouComponent d c ((criticalIter d c)^[j] ((criticalIter d c)^[i] 0))=_
  rw [←iterate_add_apply];rfl

lemma criticalPhase_periodic {d n:ℕ}(hd:2≤d){c:ℂ}(h0:(0:ℂ)∈interior (filledJuliaSet d c))
    (hCycle:(criticalIter d c)^[n] '' criticalPhase d c 0=criticalPhase d c 0)(i:ℕ):
    criticalPhase d c (n+i)=criticalPhase d c i:=by
  have hN : criticalPhase d c n=criticalPhase d c 0:=by
    have h:=criticalPhase_image_iter hd h0 0 n
    rw [add_zero,hCycle] at h;exact h.symm
  rw [show n+i=i+n by omega,←criticalPhase_image_iter hd h0 n i,hN,criticalPhase_image_iter hd h0 0 i,add_zero]
  
/-- A prescribed true conformal open chart onto a bounded Jordan
domain extends to its true closed chart. -/
theorem actual_conformal_closed_extension {V:Set ℂ}{P:ℂ→ℂ}
    (hD:DifferentiableOn ℂ P (ball 0 1))(hB:BijOn P (ball 0 1) V)
    (hV:Bornology.IsBounded V)(hJ:TauCeti.IsJordanCurve (frontier V)):
    ∃ B:ℂ→ℂ,JordanChart B ∧ EqOn B P (ball 0 1) ∧
      BijOn B (closedBall 0 1) (closure V):=by
  have hI:=hB.image_eq
  haveI:LocallyConnectedSpace (frontier (P '' ball 0 1)):=hI.symm ▸ hJ.locallyConnectedSpace
  obtain ⟨B,hBc,hBe⟩:=TauCeti.exists_continuousOn_closedBall_eqOn_of_locallyConnectedSpace_frontier hD hB.injOn (hI.symm ▸ hV)
  have hBi:=TauCeti.injOn_closedBall_of_isJordanCurve_frontier hD hB.injOn (hI.symm ▸ hV) (hI.symm ▸ hJ) hBc hBe
  have hC:ContinuousOn B (closure (ball (0:ℂ) 1)):=by rwa [closure_ball _ one_ne_zero]
  have hImg:=TauCeti.image_closure_eq_closure_image isBounded_ball hC hBe
  rw [closure_ball _ one_ne_zero,hI] at hImg
  exact ⟨B,⟨hBc,hBi,hD.congr fun x hx=>hBe hx⟩,hBe,⟨hImg ▸ mapsTo_image _ _,hBi,hImg ▸ surjOn_image _ _⟩⟩

theorem critical_phase_disjoint {d n:ℕ}{c:ℂ}
    (hDist:∀ i < n,∀ j < n,i≠j → criticalPhase d c i≠criticalPhase d c j)
    {i j:ℕ}(hi:i < n)(hj:j < n)(hij:i≠j):
    Disjoint (criticalPhase d c i) (criticalPhase d c j):=by
  refine disjoint_left.2 fun z hz hz'=>hDist i hi j hj hij ?_
  exact (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm

lemma actual_noncritical_remaining_return {d n:ℕ}(hd:2≤d){c:ℂ}
    (h0:(0:ℂ)∈interior (filledJuliaSet d c))
    (hCycle:(criticalIter d c)^[n] '' criticalPhase d c 0=criticalPhase d c 0)
    (hDist:∀ i < n,∀ j < n,i≠j → criticalPhase d c i≠criticalPhase d c j)
    {i:ℕ}(hi0:0 < i)(hi:i < n):
    BijOn ((criticalIter d c)^[n-i]) (criticalPhase d c i) (criticalPhase d c 0) ∧
    ∃ I:ℂ→ℂ,DifferentiableOn ℂ I (criticalPhase d c 0)∧
      BijOn I (criticalPhase d c 0) (criticalPhase d c i)∧
      InvOn I ((criticalIter d c)^[n-i]) (criticalPhase d c i) (criticalPhase d c 0):=by
  have hN:criticalPhase d c n=criticalPhase d c 0:=by
    have h:=criticalPhase_image_iter hd h0 0 n
    rw [add_zero,hCycle] at h;exact h.symm
  have hAvoid (j:ℕ)(hj:j < n-i):0∉fatouComponent d c ((criticalIter d c)^[j] (orbitPoint d c 0 i)):=by
    intro he
    have hEq:(criticalIter d c)^[j] (orbitPoint d c 0 i)=orbitPoint d c 0 (j+i):=by unfold orbitPoint;rw [iterate_add_apply]
    rw [hEq] at he
    change (0:ℂ)∈criticalPhase d c (j+i) at he
    have hf:criticalPhase d c (j+i)=criticalPhase d c 0:=connectedComponentIn_eq he
    exact hDist (j+i) (by omega) 0 (by omega) (by omega) hf
  have hBi:=noncritical_iterates_bijOn hd (criticalOrbit_interior_iter hd h0 i) (n-i) hAvoid
  have hTarget:fatouComponent d c ((criticalIter d c)^[n-i] (orbitPoint d c 0 i))=criticalPhase d c 0:=by
    have hEq:(criticalIter d c)^[n-i] (orbitPoint d c 0 i)=orbitPoint d c 0 (n-i+i):=by unfold orbitPoint;rw [iterate_add_apply]
    rw [hEq]
    change criticalPhase d c (n-i+i)=_
    rwa [show n-i+i=n by omega]
  rw [hTarget] at hBi
  obtain ⟨I,hI,hIm,hInv⟩:=exists_inverse_component_iterate hd (criticalOrbit_interior_iter hd h0 i) (n-i) hAvoid
  rw [hTarget] at hI hIm
  have hRight:RightInvOn I ((criticalIter d c)^[n-i]) (criticalPhase d c 0):=by
    intro y hy;obtain ⟨x,hx,rfl⟩:=hBi.surjOn hy;rw [hInv hx]
  exact ⟨hBi,I,hI,hBi.symm ⟨hRight,hInv⟩,⟨hInv,hRight⟩⟩

/-- All physical marked disk charts, with exact remaining-iterate
alignment to the one prescribed critical-basin open coordinate. -/
theorem actual_phase_system_from_critical_chart {d n:ℕ}(hd:2≤d){c:ℂ}(hn:0<n)
    (h0:(0:ℂ)∈interior (filledJuliaSet d c))
    (hCycle:(criticalIter d c)^[n] '' criticalPhase d c 0=criticalPhase d c 0)
    (hDist:∀ i < n,∀ j < n,i≠j → criticalPhase d c i≠criticalPhase d c j)
    (hJ:∀ i < n,TauCeti.IsJordanCurve (frontier (criticalPhase d c i)))
    {P:ℂ→ℂ}(hP:DifferentiableOn ℂ P (ball 0 1))(hPB:BijOn P (ball 0 1) (criticalPhase d c 0)):
    ∃ B:ℕ→ℂ→ℂ,Sys n B ∧ JordanChart (B 0) ∧ EqOn (B 0) P (ball 0 1) ∧
      (∀ i < n,BijOn (B i) (ball 0 1) (criticalPhase d c i))∧
      (∀ i < n,BijOn (B i) (closedBall 0 1) (closure (criticalPhase d c i)))∧
      ∀ i < n,0 < i → ∀ u∈ball (0:ℂ) 1,(criticalIter d c)^[n-i] (B i u)=P u:=by
  classical
  have hG (i:ℕ)(hi:i < n):∃ Q:ℂ→ℂ,DifferentiableOn ℂ Q (ball 0 1)∧
      BijOn Q (ball 0 1) (criticalPhase d c i)∧
      (i=0 → EqOn Q P (ball 0 1))∧
      (0 < i → ∀ u∈ball (0:ℂ) 1,(criticalIter d c)^[n-i] (Q u)=P u):=by
    by_cases hi0:i=0
    · subst i
      exact ⟨P,hP,hPB,fun _=>fun _ _=>rfl,fun h=>False.elim (lt_irrefl _ h)⟩
    · obtain ⟨hB,I,hI,hIB,hInv⟩:=actual_noncritical_remaining_return hd h0 hCycle hDist (by omega) hi
      refine ⟨I∘P,hI.comp hP hPB.mapsTo,hIB.comp hPB,fun h=>False.elim (hi0 h),?_⟩
      intro _ u hu
      exact hInv.2 (hPB.mapsTo hu)
  have hAll (i:Fin n):∃ B:ℂ→ℂ,JordanChart B∧
      BijOn B (ball 0 1) (criticalPhase d c i)∧
      BijOn B (closedBall 0 1) (closure (criticalPhase d c i))∧
      ((i:ℕ)=0→EqOn B P (ball 0 1))∧
      (0 < (i:ℕ) → ∀ u∈ball (0:ℂ) 1,(criticalIter d c)^[n-i] (B u)=P u):=by
    obtain ⟨Q,hQ,hQB,hQ0,hQi⟩:=hG i i.isLt
    obtain ⟨B,hB,he,hBc⟩:=actual_conformal_closed_extension hQ hQB (criticalPhase_bounded hd c i) (hJ i i.isLt)
    refine ⟨B,hB,hQB.congr (fun x hx=>(he hx).symm),hBc,?_ ,?_⟩
    · intro h x hx;exact (he hx).trans (hQ0 h hx)
    · intro h u hu;rw [he hu];exact hQi h u hu
  choose B hB hBo hBc hB0 hBi using hAll
  let D:ℕ→ℂ→ℂ:=fun i=>if h:i < n then B ⟨i,h⟩ else id
  have hD (i:ℕ)(hi:i < n):D i=B ⟨i,hi⟩:=by simp [D,hi]
  have hBo' (i:ℕ)(hi:i < n):BijOn (D i) (ball 0 1) (criticalPhase d c i):=by rw [hD i hi];exact hBo _
  refine ⟨D,⟨hn,?_,?_,?_,?_⟩,?_,?_,hBo',?_,?_⟩
  · intro i hi;rw [hD i hi];exact (hB _).diff
  · intro i hi;rw [hD i hi];exact (hB _).cont
  · intro i hi;rw [hD i hi];exact (hB _).inj'
  · intro i hi j hj hij;rw [(hBo' i hi).image_eq,(hBo' j hj).image_eq];exact critical_phase_disjoint hDist hi hj hij
  · rw [hD 0 hn];exact hB _
  · rw [hD 0 hn];exact hB0 _ rfl
  · intro i hi;rw [hD i hi];exact hBc _
  · intro i hi hi0 u hu;rw [hD i hi];exact hBi ⟨i,hi⟩ hi0 u hu

end GeneralMultibrot.ActualMotionQuasisymmetry
