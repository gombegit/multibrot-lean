/- Exact KL arithmetic when actual retained route rows have variable
finite positive first-hit height. Each column is grouped across rows
of the SAME height; b_i itself may include the union across all
heights. No disjointness between different-height rows with the
same (column,roof) is assumed. -/
module
public import GeneralMultibrot.QuasiAdditivityArithmetic

@[expose] public section
noncomputable section
open Finset
open scoped Classical BigOperators
open GeneralMultibrot.QuasiAdditivityArithmetic
namespace GeneralMultibrot.ActualRouteWidthGrouping
set_option maxHeartbeats 7000000

/-- Sum over the exact full-height groups, with no dropped row. -/
theorem exact_grouped_row_sum {R:Type} [Fintype R] (m:ℕ) (k:R→ℕ)
    (hk:∀r,1≤k r∧k r≤m) (p:R→ℝ):
    (∑i∈range m,∑r∈(univ.filter fun r:R=>k r=i+1),p r)=∑r:R,p r:=by
  classical
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  have hp:k r-1<m:=by have H:=hk r;omega
  rw [sum_eq_single (k r-1)]
  · rw [if_pos (by have H:=hk r;omega)]
  · intro i hi hne
    rw [if_neg (by intro he;apply hne;omega)]
  · intro he;exact False.elim (he (mem_range.2 hp))

/-- Exact variable-height group reduction to KL's arithmetic. Every
row uses its own actual m_r positive terminal widths and own harmonic
series bound. Column inequalities are needed only for fixed height
groups, not for all rows simultaneously. -/
theorem qa_of_variable_height_actual_rows {R:Type} [Fintype R] (m:ℕ) (hm:0<m)
    (k:R→ℕ) (hk:∀r,1≤k r∧k r≤m) (p:R→ℝ) (q:R→ℕ→ℝ) (b:ℕ→ℝ)
    (hp:∀r,0≤p r) (hq:∀r,∀i<k r,0<q r i)
    (hb:∀i<m,0<b i)
    (hSeries:∀r,p r≤harmonicWidth (q r) (k r-1))
    (hColumn:∀a<m,∀i≤a,(∑r∈(univ.filter fun r:R=>k r=a+1),q r i)≤b i)
    {X Y Z:ℝ} (hX:0≤X) (hY:0≤Y) (hRet:(5/6:ℝ)*Y≤∑r:R,p r)
    (hFirst:b 0≤X) (hTotal:∑i∈range m,b i≤Z):
    Y^2≤2*X*Z:=by
  classical
  let a(i:ℕ):ℝ:=∑r∈(univ.filter fun r:R=>k r=i+1),p r
  let B(i:ℕ):ℝ:=if i<m then b i else 1
  let a'(i:ℕ):ℝ:=if i<m then a i else 0
  have hB(i:ℕ):0<B i:=by by_cases h:i<m <;> simp [B,h,hb]
  have ha(i:ℕ):0≤a i:=sum_nonneg fun r _=>hp r
  have ha'(i:ℕ):0≤a' i:=by by_cases h:i<m <;> simp [a',h,ha]
  have hAB(i:ℕ):a' i≤harmonicWidth B i:=by
    by_cases h:i<m
    · rw [show a' i=a i from if_pos h]
      apply group_series_widths (univ.filter fun r:R=>k r=i+1) i p q B
      · exact fun r _=>hp r
      · intro r hr j hj
        have he: k r=i+1:=(mem_filter.1 hr).2
        exact hq r j (he ▸ hj)
      · exact hB
      · intro r hr
        have he:k r=i+1:=(mem_filter.1 hr).2
        exact (show k r-1=i by omega) ▸ hSeries r
      · intro j hj
        have hj':j≤ i:=by omega
        rw [show B j=b j from if_pos (hj'.trans_lt h)]
        exact hColumn i h j hj'
    · rw [show a' i=0 from if_neg h]
      exact (harmonicWidth_pos hB i).le
  have hAeq:(∑i∈range m,a' i)=∑r:R,p r:=by
    calc
      _=∑i∈range m,a i:=sum_congr rfl fun i hi=>if_pos (mem_range.1 hi)
      _=_:=exact_grouped_row_sum m k hk p
  have hBeq:(∑i∈range m,B i)=∑i∈range m,b i:=
    sum_congr rfl fun i hi=>if_pos (mem_range.1 hi)
  have hM:m-1+1=m:=Nat.sub_add_cancel hm
  apply qa_of_trimmed_route_widths a' B hB ha' hAB (m-1) hX hY
  · rw [hM,hAeq];exact hRet
  · rw [show B 0=b 0 from if_pos hm];exact hFirst
  · rw [hM,hBeq];exact hTotal

end GeneralMultibrot.ActualRouteWidthGrouping
