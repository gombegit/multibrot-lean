/- Explicit same-physical-orbit identification of every puncture in
the complete neighboring basin-coordinate system. The critical basin
uses the supplied exact normalized return sequence, and each other
phase uses the real noncritical remainder of the same orbit. -/
module
public import GeneralMultibrot.ActualHyperbolicPhaseGeometry
public import GeneralMultibrot.ActualNearRootArmStep
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.FatouComponentCover
open scoped unitInterval
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 2100000

lemma criticalPhase_mul_add {d n:ℕ}(hd:2≤d){c:ℂ}
    (h0:(0:ℂ)∈interior (filledJuliaSet d c))
    (hCycle:(criticalIter d c)^[n] '' criticalPhase d c 0=criticalPhase d c 0)
    (l i:ℕ):criticalPhase d c (l*n+i)=criticalPhase d c i:=by
  induction l with
  | zero=>simp
  | succ l ih=>
    rw [Nat.succ_mul,show l*n+n+i=n+(l*n+i) by omega,criticalPhase_periodic hd h0 hCycle,ih]

lemma phase_closure_excludes_other {d n:ℕ}{c:ℂ}
    (hDist:∀ i<n,∀ j<n,i≠j→criticalPhase d c i≠criticalPhase d c j)
    {i j:ℕ}(hi:i<n)(hj:j<n)(hij:i≠j){z:ℂ}(hz:z∈criticalPhase d c i)
    (hz':z∈closure (criticalPhase d c j)):False:=by
  obtain ⟨w,hwi,hwj⟩:=mem_closure_iff_nhds.1 hz' (criticalPhase d c i)
    ((criticalPhase_open _ _ _).mem_nhds hz)
  exact (disjoint_left.1 (critical_phase_disjoint hDist hi hj hij)) hwi hwj

theorem actual_all_phase_mark_bound {d n k:ℕ}(hd:2≤d){c a:ℂ}(hn:0<n)(hk:0<k)
    (h0:(0:ℂ)∈interior (filledJuliaSet d c))
    (hCycle:(criticalIter d c)^[n] '' criticalPhase d c 0=criticalPhase d c 0)
    (hDist:∀ i<n,∀ j<n,i≠j→criticalPhase d c i≠criticalPhase d c j)
    (hJ:∀ i<n,TauCeti.IsJordanCurve (frontier (criticalPhase d c i)))
    {Φ:ℂ→ℂ}(hΦ:DifferentiableOn ℂ Φ (ball 0 1))(hΦB:BijOn Φ (ball 0 1) (criticalPhase d c 0))
    (ha:Φ 0=a)(hPer:(criticalIter d c)^[n] a=a)
    (b:ℕ→ℂ){q:ℝ}(hq:0<q)
    (hMarks:∀ j≤k,‖b j‖≤1-q∧Φ (b j)=orbitPoint d c 0 (j*n)):
    ∃ B:ℕ→ℂ→ℂ,Sys n B∧JordanChart (B 0)∧EqOn (B 0) Φ (ball 0 1)∧
      Sys.marks n B=cycleMarkSet d c a n∧
      (∀ i<n,BijOn (B i) (ball 0 1) (criticalPhase d c i))∧
      (∀ j≤k,B 0 (b j)=orbitPoint d c 0 (j*n))∧
      (∀ e∈criticalPrefixSet d c (k*n),∃ i<n,∃ v:ℂ,‖v‖≤1-q∧B i v=e)∧
      ∀ v∈closedBall (0:ℂ) 1,v∉(range fun j:Fin k=>b j)→B 0 v∉criticalPrefixSet d c (k*n):=by
  obtain ⟨B,hS,hB0,hBΦ,hBi,hBcl,hAlign⟩:=
    actual_phase_system_from_critical_chart hd hn h0 hCycle hDist hJ hΦ hΦB
  have haU:a∈criticalPhase d c 0:=ha ▸ hΦB.mapsTo (mem_ball_self one_pos)
  have hBj (j:ℕ)(hj:j≤k):B 0 (b j)=orbitPoint d c 0 (j*n):=
    (hBΦ (mem_ball_zero_iff.2 (by linarith [(hMarks j hj).1]))).trans (hMarks j hj).2
  have hA (i:ℕ)(hi:i<n):orbitPoint d c a i∈criticalPhase d c i:=by
    have h1:=mem_image_of_mem ((criticalIter d c)^[i]) haU
    rw [criticalPhase_image_iter hd h0 0 i,add_zero] at h1
    exact h1
  have hBmark (i:ℕ)(hi:i<n):B i 0=orbitPoint d c a i:=by
    by_cases hi0:i=0
    · subst i;exact (hBΦ (mem_ball_self one_pos)).trans ha
    · obtain ⟨hBij,_,_,_,_⟩:=actual_noncritical_remaining_return hd h0 hCycle hDist (by omega) hi
      apply hBij.injOn ((hBi i hi).mapsTo (mem_ball_self one_pos)) (hA i hi)
      rw [hAlign i hi (by omega) 0 (mem_ball_self one_pos),ha]
      have hh:(criticalIter d c)^[n-i] (orbitPoint d c a i)=(criticalIter d c)^[n-i+i] a:=by
        unfold orbitPoint;rw [iterate_add_apply]
      rw [hh,show n-i+i=n by omega,hPer]
  have hE0:Sys.marks n B=cycleMarkSet d c a n:=by
    ext z
    constructor
    · rintro ⟨i,hi,rfl⟩;exact ⟨⟨i,hi⟩,(hBmark i hi).symm⟩
    · rintro ⟨i,rfl⟩;exact ⟨i,i.isLt,(hBmark i i.isLt).symm⟩
  have hOrbitPhase (j:ℕ):orbitPoint d c 0 j∈criticalPhase d c (j%n):=by
    have he:orbitPoint d c 0 j∈criticalPhase d c j:=mem_connectedComponentIn (criticalOrbit_interior_iter hd h0 j)
    have hj: (j/n)*n+j%n=j:=by rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
    -- avoid rewriting the physical orbit when converting its phase
    have hEq:criticalPhase d c j=criticalPhase d c (j%n):=by
      conv_lhs => rw [←hj]
      exact criticalPhase_mul_add hd h0 hCycle (j/n) (j%n)
    exact hEq ▸ (mem_connectedComponentIn (criticalOrbit_interior_iter hd h0 j))
  refine ⟨B,hS,hB0,hBΦ,hE0,hBi,hBj,?_,?_⟩
  · rintro e ⟨j,rfl⟩
    let i:=j.val%n
    let l:=j.val/n
    have hi:i<n:=Nat.mod_lt _ hn
    have hl:l<k:=(Nat.div_lt_iff_lt_mul hn).2 j.isLt
    have hji:l*n+i=j.val:=by dsimp [l,i];rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
    by_cases hi0:i=0
    · refine ⟨0,hn,b l,(hMarks l hl.le).1,?_⟩
      rw [hBj l hl.le,show l*n=j.val by omega]
    · have hl':l+1≤k:=by omega
      obtain ⟨hBij,_,_,_,_⟩:=actual_noncritical_remaining_return hd h0 hCycle hDist (by omega) hi
      have hV:orbitPoint d c 0 j.val∈criticalPhase d c i:=hOrbitPhase _
      have hbV:b (l+1)∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 (by linarith [(hMarks (l+1) hl').1])
      refine ⟨i,hi,b (l+1),(hMarks (l+1) hl').1,?_⟩
      apply hBij.injOn ((hBi _ hi).mapsTo hbV) hV
      rw [hAlign i hi (by omega) _ hbV,(hMarks (l+1) hl').2]
      have hh:(criticalIter d c)^[n-i] (orbitPoint d c 0 j.val)=orbitPoint d c 0 (n-i+j.val):=by
        unfold orbitPoint;rw [iterate_add_apply]
      rw [hh,show n-i+j.val=(l+1)*n by rw [Nat.succ_mul];omega]
  · intro v hv hvP hEv
    obtain ⟨j,hj⟩:=hEv
    change orbitPoint d c 0 j.val=B 0 v at hj
    let i:=j.val%n
    let l:=j.val/n
    have hi:i<n:=Nat.mod_lt _ hn
    have hl:l<k:=(Nat.div_lt_iff_lt_mul hn).2 j.isLt
    have hji:l*n+i=j.val:=by dsimp [l,i];rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
    have hvCl:B 0 v∈closure (criticalPhase d c 0):=(hBcl 0 hn).mapsTo hv
    by_cases hi0:i=0
    · have hEq:B 0 (b l)=B 0 v:=by
        rw [hBj l hl.le,show l*n=j.val by omega,hj]
      have hEq':b l=v:=hB0.inj (ball_subset_closedBall (mem_ball_zero_iff.2
        (by linarith [(hMarks l hl.le).1]))) hv hEq
      exact hvP ⟨⟨l,hl⟩,hEq'⟩
    · have hIn:orbitPoint d c 0 j.val∈criticalPhase d c i:=hOrbitPhase _
      exact phase_closure_excludes_other hDist hi hn hi0 hIn (by rw [hj];exact hvCl)

end GeneralMultibrot.ActualMotionQuasisymmetry
