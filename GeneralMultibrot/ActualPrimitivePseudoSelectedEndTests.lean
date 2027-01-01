/- Literal selected oriented arc subsets of the actual Base carrier.
Every normalized compact gap interval comes from its own genuine
canonical ideal J; pairwise disjointness under all integer shifts
is derived from true oriented class inequivalence. Exact weight
X=W−2≤ell is the checked physical length-area theorem. The single
extra interval-trim unit and single metric-normalization unit are
kept separate. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoNarrowEndMetrics
public import GeneralMultibrot.CanonicalBoundaryQUFull
public import GeneralMultibrot.CanonicalQuadIntegralD
public import GeneralMultibrot.ActualPrimitiveCycleIndex
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveQuantitative GeneralMultibrot.CanonicalPeriodicGapArea
open GeneralMultibrot.PrimitiveActualEndMetric GeneralMultibrot.ActualPrimitivePseudoNarrowCompactGapIntervals
open GeneralMultibrot.ActualPrimitivePseudoNarrowIdealWidthUpper
open GeneralMultibrot.ActualPrimitiveCycleIndex
namespace GeneralMultibrot.ActualPrimitivePseudoSelectedEndTests
set_option maxHeartbeats 3200000

/-- All actual selected oriented classes at one end give the true
normalized complement metric with area at most lw−sum X+2#F+1.
Its compact interval choices preserve every selected class. -/
theorem actual_selected_oriented_end_metric {p:ℕ}[NeZero p]{Y:Set ℂ}{N:Option (Fin p)→Filter ℂ}
    {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}(H:Sys Y N P h)
    {κ w Wout Cerr:ℝ}(A:Arcs p κ w Wout Cerr)(b:A.Arc→Arc P h)
    (hneq:∀α β,α≠β→¬(b α).Eqv (b β))
    (hWt:∀α,A.X α=(b α).wid-2)(hB:∀α,(b α).e=some (phase (A.asrc α)))
    (hLw:∀i,A.lw i=1/h (some (phase i)))(i:ZMod p)(F:Finset A.Arc)(hSrc:∀α∈F,A.asrc α=i):
    let k:=h (some (phase i))
    let L:=A.lw i-(∑α∈F,A.X α)+2*F.card+1
    ∃l r:F→ℝ,∃ε>0,ε≤1/8∧0≤L∧8*ε*(L+1)≤1∧
      (∀u:F,l u<r u∧Icc (l u) (r u)⊆(b u.val).J)∧
      let C:=(·/k) '' Cm (fun u=> -r u) (fun u=> -l u)
      (∀x:ℝ,∀n:ℤ,infDist (x+(1/k)*(n:ℝ)) C≤1↔infDist x C≤1)∧
      (∫⁻w,(density (1/k) {x|infDist x C≤1} w)^2)≤ENNReal.ofReal L:=by
  classical
  intro k L
  have hk:0<k:=H.pos _
  have hE(u:F):(b u.val).e=some (phase i):=by rw [hB,hSrc _ u.property]
  have hInt(u:F):∃l r:ℝ,l<r∧(b u.val).J=Ioo l r := H.Jv_Ioo (b u.val).L (b u.val).N
  choose lo hi hlt hJ using hInt
  have hDis:∀u v:F,∀n:ℤ,(u≠v∨n≠0)→Disjoint (Ioo (lo u) (hi u)) (Ioo (lo v+n) (hi v+n)):=by
    intro u v n hDiff
    apply disjoint_left.2
    intro x hx hy
    have hxu:x∈(b u.val).J:=by rw [hJ u];exact hx
    have hxv:x-(n:ℝ)∈(b v.val).J:=by rw [hJ v];exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
    by_cases huv:u=v
    · subst v
      have hn:=H.trans_disj (b u.val).L (b u.val).N (n:=n) (show x-(n:ℝ)∈Jv _ _ _ from hxv) (by change x-(n:ℝ)+(n:ℝ)∈(b u.val).J;simpa using hxu)
      exact hDiff.elim (fun h=>h rfl) (fun h=>h hn)
    · have heq:=Arc.eqv_of_meet H ((hE u).trans (hE v).symm) (n:=-n) hxu (by simpa [sub_eq_add_neg] using hxv)
      exact hneq u.val v.val (fun he=>huv (Subtype.ext he)) heq
  have hWeight(u:F):A.X u.val≤(hi u-lo u)/k:=by
    obtain ⟨R⟩:=exists_rec H GeneralMultibrot.CanonicalQuadIntegral.quadMap (b u.val)
    have he:=actual_canonical_weight_le_ideal H (b u.val) R
    have hEll:(b u.val).ell=(hi u-lo u)/k:=by rw [Arc.ell,hJ u,Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.2 (hlt u).le),hE]
    rw [hWt,←hEll];exact he
  obtain ⟨l,r,hlr,hPer,hEnergy⟩:=actual_compact_gap_metric (X:=fun u:F=>A.X u.val) hk hlt hWeight hDis
  have hSum:(∑u:F,A.X u.val)=∑α∈F,A.X α:=by rw [←Finset.sum_attach F];rfl
  have hCard:Fintype.card F=F.card:=Fintype.card_coe _
  have hL0:∑α∈F,A.X α≤A.lw i:=by
    have hSumLe:(∑α∈F,A.X α)≤∑α with A.asrc α=i,A.X α:=
      Finset.sum_le_sum_of_subset_of_nonneg (fun α hα=>Finset.mem_filter.2 ⟨Finset.mem_univ _,hSrc α hα⟩) (fun α _ _=>A.X_nonneg α)
    have hI:=A.inc_le i
    have hV:=A.V_nonneg i
    linarith
  have hL:0≤L:=by dsimp [L];positivity [sub_nonneg.2 hL0]
  let ε:=1/(8*(L+1))
  have hε:0<ε:=one_div_pos.2 (by positivity)
  have hε8:ε≤1/8:=by dsimp [ε];exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hεB:8*ε*(L+1)≤1:=by
    have hPos:0<L+1:=by linarith
    change 8*(1/(8*(L+1)))*(L+1)≤1
    have heq:8*(1/(8*(L+1)))*(L+1)=1:=by field_simp [hPos.ne'] <;> ring
    exact le_of_eq heq
  refine ⟨l,r,ε,hε,hε8,hL,hεB,?_,hPer,?_⟩
  · intro u
    exact ⟨(hlr u).2.1,by rw [hJ u];exact fun z hz=>⟨(hlr u).1.trans_le hz.1,hz.2.trans_lt (hlr u).2.2⟩⟩
  · have hLweq:A.lw i=1/k:=hLw i
    rw [hSum,hCard] at hEnergy
    simpa only [L,hLweq] using hEnergy

end GeneralMultibrot.ActualPrimitivePseudoSelectedEndTests
