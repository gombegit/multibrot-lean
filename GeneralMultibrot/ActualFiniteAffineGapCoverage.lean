/- Every finite forbidden interior angle not on a marked endpoint
lies in an actual new sibling gap of some depth at most the horizon.
This is an arithmetic finite-word lemma, independent of parameter
copy connectedness or any tuning homeomorphism. -/
module
public import GeneralMultibrot.TopologyCore
public import Mathlib.Data.Int.Interval
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function
namespace GeneralMultibrot.ActualFiniteAffineGapCoverage
set_option maxHeartbeats 2000000

theorem first_gap_of_no_selected_strip {D A B θ:ℝ}{S:Set ℤ}
    (hD:0<D)(hAB:A<B){jA jB:ℤ}
    (hA:D*A=A+jA)(hB:D*B=B+jB)(hS:S⊆Icc jA jB)
    (hjA:jA∈S)(hjB:jB∈S)(hθ:θ∈Ioo A B)
    (hEnd:∀i∈S,θ≠(A+(i:ℝ))/D∧θ≠(B+(i:ℝ))/D)
    (hNo:∀i∈S,θ∉Ioo ((A+(i:ℝ))/D) ((B+(i:ℝ))/D)):
    ∃ i j:ℤ,i∈S ∧ j∈S ∧ i<j ∧ (∀k∈S,¬(i<k∧k<j)) ∧
      (B+(i:ℝ))/D<θ ∧ θ<(A+(j:ℝ))/D:=by
  classical
  have hFin:S.Finite:=(Set.finite_Icc jA jB).subset hS
  have hSplit : ∀ i∈S,(B+(i:ℝ))/D<θ ∨ θ<(A+(i:ℝ))/D:=by
    intro i hi
    by_contra! h
    apply hNo i hi
    exact ⟨lt_of_le_of_ne h.2 (hEnd i hi).1.symm,
      lt_of_le_of_ne h.1 (hEnd i hi).2⟩
  let L:Finset ℤ:=hFin.toFinset.filter (fun (i:ℤ)=>(B+(i:ℝ))/D<θ)
  let U:Finset ℤ:=hFin.toFinset.filter (fun (i:ℤ)=>θ<(A+(i:ℝ))/D)
  have hL (i:ℤ):i∈L↔i∈S∧(B+(i:ℝ))/D<θ:=by simp [L]
  have hU (i:ℤ):i∈U↔i∈S∧θ<(A+(i:ℝ))/D:=by simp [U]
  have hLeft:(A+(jA:ℝ))/D=A:=by
    rw [div_eq_iff hD.ne'];linarith
  have hRight:(B+(jB:ℝ))/D=B:=by
    rw [div_eq_iff hD.ne'];linarith
  have hLn:L.Nonempty:=⟨jA,(hL _).2 ⟨hjA,(hSplit jA hjA).resolve_right (by rw [hLeft];exact hθ.1.not_gt)⟩⟩
  have hUn:U.Nonempty:=⟨jB,(hU _).2 ⟨hjB,(hSplit jB hjB).resolve_left (by rw [hRight];exact hθ.2.not_gt)⟩⟩
  let i:=L.max' hLn
  let j:=U.min' hUn
  have hiL:i∈L:=Finset.max'_mem L hLn
  have hjU:j∈U:=Finset.min'_mem U hUn
  obtain ⟨hiS,hiθ⟩:=(hL i).1 hiL
  obtain ⟨hjS,hθj⟩:=(hU j).1 hjU
  have hij:i<j:=by
    by_contra! h
    have hR:(j:ℝ)≤i:=by exact_mod_cast h
    have hh: (A+(j:ℝ))/D<(B+(i:ℝ))/D:=(div_lt_div_iff_of_pos_right hD).2 (by linarith)
    exact (lt_irrefl _) (hiθ.trans (hθj.trans hh))
  refine ⟨i,j,hiS,hjS,hij,?_,hiθ,hθj⟩
  intro k hk ⟨hik,hkj⟩
  rcases hSplit k hk with h|h
  · exact (not_le_of_gt hik) (Finset.le_max' _ _ ((hL k).2 ⟨hk,h⟩))
  · exact (not_le_of_gt hkj) (Finset.min'_le _ _ ((hU k).2 ⟨hk,h⟩))

theorem finite_gap_coverage {D A B:ℝ}{S:Set ℤ}
    (hD:0<D)(hAB:A<B){jA jB:ℤ}
    (hA:D*A=A+jA)(hB:D*B=B+jB)(hS:S⊆Icc jA jB)
    (hjA:jA∈S)(hjB:jB∈S)
    (core:ℕ→Set ℝ)(word:List ℤ→ℝ→ℝ)
    (hCore0:core 0=Ioo A B)
    (hCoreS:∀ j,core (j+1)=⋃i:S,(fun v:ℝ=>(v+(i.val:ℝ))/D) '' core j)
    (hWord0:∀t,word [] t=t)
    (hWordS:∀ i w t,word (i::w) t=(word w t+i)/D):
    ∀ l:ℕ,∀{θ:ℝ},θ∈Ioo A B→θ∉core l→
    (∀w:List ℤ,w.length≤l→(∀i∈w,i∈S)→θ≠word w A ∧ θ≠word w B)→
    ∃(w:List ℤ)(i j:ℤ),w.length+1≤l ∧ (∀k∈w,k∈S) ∧
      i∈S ∧ j∈S ∧ i<j ∧ (∀k∈S,¬(i<k∧k<j)) ∧
      word (w++[i]) B<θ ∧ θ<word (w++[j]) A:=by
  classical
  intro l
  induction l with
  | zero=>intro θ hθ hNo hEnd; rw [hCore0] at hNo; exact (hNo hθ).elim
  | succ l ih =>
    intro θ hθ hNo hEnd
    by_cases hStrip:∃ i∈S,θ∈Ioo ((A+(i:ℝ))/D) ((B+(i:ℝ))/D)
    · obtain ⟨i,hi,hθStrip⟩:=hStrip
      let t:=D*θ-(i:ℝ)
      have ht:t∈Ioo A B:=by
        have hL: A+(i:ℝ)<θ*D := (div_lt_iff₀ hD).1 hθStrip.1
        have hU:θ*D<B+(i:ℝ):=(lt_div_iff₀ hD).1 hθStrip.2
        dsimp [t];constructor <;> nlinarith
      have hθEq:(t+(i:ℝ))/D=θ:=by dsimp [t];field_simp <;> ring
      have htNo:t∉core l:=by
        intro hT
        apply hNo
        rw [hCoreS]
        exact mem_iUnion.2 ⟨⟨i,hi⟩,t,hT,hθEq⟩
      have htEnd:∀ w:List ℤ,w.length≤l→(∀k∈w,k∈S)→
          t≠word w A∧t≠word w B:=by
        intro w hwLen hw
        have hEnd' := hEnd (i::w) (by simp;omega) (by intro k hk;rcases List.mem_cons.1 hk with rfl|hk;exact hi;exact hw k hk)
        constructor
        · intro ht'
          apply hEnd'.1
          rw [hWordS]
          rw [←ht',hθEq]
        · intro ht'
          apply hEnd'.2
          rw [hWordS]
          rw [←ht',hθEq]
      obtain ⟨w,a,b,hwLen,hw,ha,hb,hab,hAdj,hL,hU⟩:=ih ht htNo htEnd
      refine ⟨i::w,a,b,by simp;omega,?_,ha,hb,hab,hAdj,?_,?_⟩
      · intro k hk;rcases List.mem_cons.1 hk with rfl|hk;exact hi;exact hw k hk
      · rw [List.cons_append,hWordS]
        rw [←hθEq]
        exact (div_lt_div_iff_of_pos_right hD).2 (by linarith)
      · rw [List.cons_append,hWordS]
        rw [←hθEq]
        exact (div_lt_div_iff_of_pos_right hD).2 (by linarith)
    · have hNoStrip:∀ i∈S,θ∉Ioo ((A+(i:ℝ))/D) ((B+(i:ℝ))/D):=fun i hi hh=>hStrip ⟨i,hi,hh⟩
      have hEnds:∀i∈S,θ≠(A+(i:ℝ))/D∧θ≠(B+(i:ℝ))/D:=by
        intro i hi
        simpa [hWordS,hWord0] using hEnd [i] (by simp) (by simpa using hi)
      obtain ⟨i,j,hi,hj,hij,hAdj,hL,hU⟩:=first_gap_of_no_selected_strip hD hAB hA hB hS hjA hjB hθ hEnds hNoStrip
      refine ⟨[],i,j,by simp,by simp,hi,hj,hij,hAdj,?_,?_⟩
      · simpa [hWordS,hWord0] using hL
      · simpa [hWordS,hWord0] using hU

end GeneralMultibrot.ActualFiniteAffineGapCoverage
