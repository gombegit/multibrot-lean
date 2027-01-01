/- The actual nonrecurrent Yoccoz times: one genuine strictly nested
physical ring recurs along infinitely many sparse critical-value
iterates. Every pulled ring has exactly one sheet, both entire inner
and outer pieces, and all intermediate physical branches avoid zero. -/
module
public import GeneralMultibrot.ActualMultiNonreturnStrictRings
public import GeneralMultibrot.ActualFiniteMultiOrbitPieceFamily
public import GeneralMultibrot.ActualMultiNonreturnValueBranches
public import GeneralMultibrot.ActualFiniteOrbitPieceFamily
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualNoncentralFirstKingdom
open GeneralMultibrot.ActualNonreturnValueBranches GeneralMultibrot.ActualRepellingFixedStar
open GeneralMultibrot.ActualNonreturnStrictRings GeneralMultibrot.ActualFiniteOrbitPieceFamily
open GeneralMultibrot.ActualMultiNonreturnStrictRings GeneralMultibrot.ActualFiniteMultiOrbitPieceFamily
open GeneralMultibrot.ActualMultiNonreturnValueBranches GeneralMultibrot.ActualMultiStarGeometry GeneralMultibrot.ActualMultiStarEscape
namespace GeneralMultibrot.ActualMultiNonreturnSparseTimes
set_option maxHeartbeats 1800000

/-- Every actual infinite strict-ring index family contains an
infinite subfamily with literally identical inner and outer pieces,
because the genuine depth-(N+r) orbit puzzle family is finite. -/
theorem actual_recurrently_identical_multi_strict_ring {d Q N r:ℕ}(hd:2≤d)(hQ:0<Q)(hr:0 < r){c:ℂ}
    (hc:c∈RepellingInfinite d){R:ℝ}(hR:0 < R)
    (hInf:{j:ℕ|closure (multiOrbitPiece hd c Q R (N+r) j)⊆multiOrbitPiece hd c Q R N j}.Infinite):
    ∃j₀:ℕ,closure (multiOrbitPiece hd c Q R (N+r) j₀)⊆multiOrbitPiece hd c Q R N j₀∧
      {j:ℕ|multiOrbitPiece hd c Q R (N+r) j=multiOrbitPiece hd c Q R (N+r) j₀}.Infinite:=by
  let P:=multiOrbitPiece hd c Q R (N+r)
  let J:={j:ℕ|closure (P j)⊆multiOrbitPiece hd c Q R N j}
  have hJ:J.Infinite:=hInf
  have hFin:(P '' J).Finite:=(actual_finite_multiOrbitPiece_family hd hQ hc hR (N+r)).subset (image_subset_range _ _)
  by_contra hNo
  apply hJ
  apply Set.Finite.of_finite_fibers P hFin
  rintro Q ⟨j,hj,rfl⟩
  have hAll:{i:ℕ|P i=P j}.Finite:=by
    by_contra hInf'
    exact hNo ⟨j,hj,hInf'⟩
  exact hAll.subset (fun i hi=>hi.2)

/-- Fully physical degree-one nonreturning family of sparse times.
This is the dynamic input of the parameter ring-capacity transfer;
that transfer is a separate theorem, not assumed here. -/
theorem actual_multi_nonreturn_sparse_degree_one_times {d Q N:ℕ}(hd:2≤d)(hQ:0<Q){c:ℂ}
    (hc:c∈RepellingInfinite d){R:ℝ}(hR:0 < R)
    (hNo:∀i:ℕ,0 < i → criticalOrbit d c i∉multiPiece hd c Q R N 0)
    :
    ∃r:ℕ,0 < r∧∃j₀:ℕ,closure (multiOrbitPiece hd c Q R (N+r) j₀)⊆multiOrbitPiece hd c Q R N j₀∧
    ∃k:ℕ→ℕ,
      (∀i:ℕ,r≤k i)∧(∀i:ℕ,k i+r≤k (i+1))∧
      (∀i:ℕ,criticalOrbit d c (k i+1)∈multiOrbitPiece hd c Q R (N+r) j₀)∧
      (∀i:ℕ,BijOn ((criticalIter d c)^[k i]) (multiOrbitPiece hd c Q R (N+k i) 1) (multiOrbitPiece hd c Q R N j₀))∧
      (∀i:ℕ,((criticalIter d c)^[k i]) '' multiOrbitPiece hd c Q R (N+r+k i) 1=multiOrbitPiece hd c Q R (N+r) j₀)∧
      (∀i j:ℕ,j≤k i→(0:ℂ)∉((criticalIter d c)^[j]) '' multiOrbitPiece hd c Q R (N+k i) 1):=by
  classical
  obtain ⟨r,hr,hInf⟩:=actual_infinitely_many_strict_multi_rings hd hQ hc hR hNo
  obtain ⟨j₀,hCl,hRec⟩:=actual_recurrently_identical_multi_strict_ring hd hQ hr hc hR hInf
  let P:=multiOrbitPiece hd c Q R (N+r)
  have hTimes(B:ℕ):∃k:ℕ,B≤k∧P (k+1)=P j₀:=by
    obtain ⟨j,hj,hB⟩:=hRec.exists_gt B
    exact ⟨j-1,by omega,by rw [show j-1+1=j by omega];exact hj⟩
  choose g hg hg' using hTimes
  let k:ℕ→ℕ:=Nat.rec (g r) (fun _ p=>g (p+r))
  have hkStep(i:ℕ):k i+r≤k (i+1):=hg _
  have hkBase:r≤k 0:=hg r
  have hkAll(i:ℕ):r≤k i:=by induction i with | zero=>exact hkBase | succ i ih=>have h:=hkStep i;omega
  have hPI(i:ℕ):P (k i+1)=P j₀:=by cases i <;> exact hg' _
  have hPO(i:ℕ):multiOrbitPiece hd c Q R N (k i+1)=multiOrbitPiece hd c Q R N j₀:=by
    let w:=criticalOrbit d c j₀
    have hw0:w∈P j₀:=multiOrbitPiece_mem hd hQ hc hR (N+r) j₀
    have hw1:w∈P (k i+1):=(hPI i).symm ▸ hw0
    have hwP: w∈multiOrbitPiece hd c Q R N (k i+1):=multiPiece_antitone hd hQ hc hR (by omega) hw1
    have hwQ:w∈multiOrbitPiece hd c Q R N j₀:=multiPiece_antitone hd hQ hc hR (by omega) hw0
    exact (connectedComponentIn_eq hwP).trans (connectedComponentIn_eq hwQ).symm
  refine ⟨r,hr,j₀,hCl,k,hkAll,hkStep,?_,?_,?_,?_⟩
  · intro i
    change criticalOrbit d c (k i+1)∈P j₀
    rw [←hPI i]
    exact multiOrbitPiece_mem hd hQ hc hR (N+r) (k i+1)
  · intro i
    have h:=actual_multi_nonreturn_value_branch_bijective hd hQ hc hR hNo (k i) 1 one_pos
    rwa [Nat.add_comm 1 (k i),hPO i] at h
  · intro i
    have h:=multiOrbit_iterate_image hd hQ hc hR (N+r) (k i) 1
    change ((criticalIter d c)^[k i]) '' multiOrbitPiece hd c Q R (N+r+k i) 1=multiOrbitPiece hd c Q R (N+r) (1+k i) at h
    rw [h,Nat.add_comm 1 (k i)]
    exact hPI i
  · intro i j hj
    have hEq:N+k i-j+j=N+k i:=by omega
    have h:=multiOrbit_iterate_image hd hQ hc hR (N+k i-j) j 1
    rw [hEq] at h
    change ((criticalIter d c)^[j]) '' multiOrbitPiece hd c Q R (N+k i) 1=multiOrbitPiece hd c Q R (N+k i-j) (1+j) at h
    rw [h]
    exact nonreturn_multiOrbitPiece_excludes_zero hd hQ hc hR hNo (by omega) (by omega)

end GeneralMultibrot.ActualMultiNonreturnSparseTimes
