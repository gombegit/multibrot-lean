/- Finite critical horizontal levels can be removed by induction on
their exact count. No sorting, asymptotic limit, or zero-measure
assertion about the physical exceptional level is needed: the
two clean subbands are disjoint, and dropping the level only
decreases the nonnegative actual area. -/
module
public import GeneralMultibrot.ActualAnalyticRingLevel
public import GeneralMultibrot.ActualFiniteStripBandLifts

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Real
namespace GeneralMultibrot.ActualDrachFiniteHeightSplit
open GeneralMultibrot.ActualAnalyticRingLevel GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualFiniteStripBandLifts GeneralMultibrot.CanonicalQuadCore
set_option maxHeartbeats 2000000

/-- Exact finite deletion of heights: the clean-band lower estimates
sum without an exceptional-level area subtraction. -/
theorem finite_clean_interval_area {Q:Finset ℝ}{H:ℝ→ℝ→ℝ≥0∞}{C D:ℝ≥0∞}
    {a₀ b₀:ℝ}(hMerge:∀a t b:ℝ,a₀≤a→a<t→t<b→b≤b₀→H a t+H t b≤H a b)
    (hClean:∀a b:ℝ,a₀≤a→a<b→b≤b₀→Disjoint (Ioo a b) (Q:Set ℝ)→
      C*ENNReal.ofReal (b-a)≤D*H a b):
    ∀a b:ℝ,a₀≤a→a<b→b≤b₀→C*ENNReal.ofReal (b-a)≤D*H a b:=by
  classical
  have key:∀n:ℕ,∀a b:ℝ,a₀≤a→a<b→b≤b₀→
      (Q.filter (·∈Ioo a b)).card≤n→C*ENNReal.ofReal (b-a)≤D*H a b:=by
    intro n
    induction n with
    | zero=>
      intro a b hA hab hB hn
      apply hClean a b hA hab hB
      rw [Set.disjoint_left]
      intro t ht hQ
      have htQ:t∈Q.filter (·∈Ioo a b):=Finset.mem_filter.2 ⟨hQ,ht⟩
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hn)] at htQ
      simp at htQ
    | succ n ih=>
      intro a b hA hab hB hn
      rcases (Q.filter (·∈Ioo a b)).eq_empty_or_nonempty with h0|⟨t,ht⟩
      · exact ih a b hA hab hB (by rw [h0];simp)
      obtain ⟨htQ,ht⟩:=Finset.mem_filter.1 ht
      have hcard:∀u v:ℝ,Ioo u v⊆Ioo a b→t∉Ioo u v→(Q.filter (·∈Ioo u v)).card≤n:=by
        intro u v huv hnt
        have hProper:Q.filter (·∈Ioo u v)⊂Q.filter (·∈Ioo a b):=by
          refine Finset.ssubset_iff_subset_ne.2 ⟨fun z hz=>?_,fun he=>?_⟩
          · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hz).1,huv (Finset.mem_filter.1 hz).2⟩
          · exact hnt (Finset.mem_filter.1 (he.symm ▸ Finset.mem_filter.2 ⟨htQ,ht⟩)).2
        have H:=Finset.card_lt_card hProper
        omega
      have h1:=ih a t hA ht.1 (ht.2.le.trans hB) (hcard a t
        (Ioo_subset_Ioo_right ht.2.le) (fun h=>lt_irrefl _ h.2))
      have h2:=ih t b (hA.trans ht.1.le) ht.2 hB (hcard t b
        (Ioo_subset_Ioo_left ht.1.le) (fun h=>lt_irrefl _ h.1))
      calc
        _=C*(ENNReal.ofReal (t-a)+ENNReal.ofReal (b-t)):=by
          rw [←ENNReal.ofReal_add (sub_nonneg.mpr ht.1.le) (sub_nonneg.mpr ht.2.le)]
          congr 1
          ring
        _=C*ENNReal.ofReal (t-a)+C*ENNReal.ofReal (b-t):=mul_add _ _ _
        _≤D*H a t+D*H t b:=add_le_add h1 h2
        _≤D*H a b:=by rw [←mul_add];gcongr;exact hMerge a t b hA ht.1 ht.2 hB
  intro a b hA hab hB
  exact key _ a b hA hab hB le_rfl

/-- The target physical band is measured by its actual marked
height, not a chosen model or puncture coordinate. -/
def physicalBand {V K:Set ℂ}{A:RingCoordinates V K}
    (M:MarkedRingHeight A)(a b:ℝ):Set ℂ:=
  {z|(A.h*M.u z)∈Ioo a b}

theorem physicalBand_open {V K:Set ℂ}{A:RingCoordinates V K}
    (M:MarkedRingHeight A)(a b:ℝ):IsOpen (physicalBand M a b):=
  isOpen_Ioo.preimage (continuous_const.mul M.cont)

theorem physicalBand_middle {V K:Set ℂ}{A:RingCoordinates V K}
    (M:MarkedRingHeight A){a b:ℝ}(ha:0≤a)(hb:b≤A.h)(hK:K⊆V):
    physicalBand M a b⊆V\K:=by
  intro z hz
  have h:=A.chart.af.h_pos
  constructor
  · by_contra hn
    have hh:=hz.2
    change A.h*M.u z<b at hh
    rw [M.high z hn,mul_one] at hh
    linarith
  · intro hzK
    have hh:=hz.1
    change a<A.h*M.u z at hh
    rw [M.low z hzK,mul_zero] at hh
    linarith

/-- Every point in an actual regular physical band has an exact
fundamental-coordinate representative, and every such strip
representative lies in the band. -/
theorem physicalBand_eq_image {V K:Set ℂ}{A:RingCoordinates V K}
    (M:MarkedRingHeight A){a b:ℝ}(ha:0≤a)(hb:b≤A.h)(hK:K⊆V):
    physicalBand M a b=A.P '' fundamentalBand a b:=by
  refine subset_antisymm ?_ ?_
  · intro z hz
    obtain ⟨w,hw,rfl⟩:=A.chart.af.surj z (physicalBand_middle M ha hb hK hz)
    have hIm:w.im∈Ioo a b:=by
      change A.h*M.u (A.P w)∈Ioo a b at hz
      have hVal:A.h*(w.im/A.h)=w.im:=by field_simp [A.chart.af.h_pos.ne'] <;> ring
      rwa [M.strip w hw,hVal] at hz
    let n:ℤ:=-⌊w.re⌋
    have hRep:w.re+(n:ℝ)∈Ico 0 1:=by
      dsimp [n]
      push_cast
      constructor <;> linarith [Int.floor_le w.re,Int.lt_floor_add_one w.re]
    refine ⟨w+(n:ℂ),⟨by simpa using hRep,by simpa using hIm⟩,A.chart.af.per hw n⟩
  · rintro _ ⟨w,hw,rfl⟩
    have hwS:=extendedBand_strip ha hb (fundamentalBand_sub a b hw)
    change A.h*M.u (A.P w)∈Ioo a b
    have hVal:A.h*(w.im/A.h)=w.im:=by field_simp [A.chart.af.h_pos.ne'] <;> ring
    rw [M.strip w hwS,hVal]
    exact hw.2

/-- Genuine physical band area is superadditive under splitting at
one intermediate height, by literal disjointness. -/
theorem physicalBand_area_merge {V K X:Set ℂ}{A:RingCoordinates V K}
    (M:MarkedRingHeight A){F:ℂ→ℂ}(hX:IsOpen X)(hF:Continuous F)
    {ρ:ℂ→ℝ≥0∞}{a t b:ℝ}(hat:a<t)(htb:t<b):
    let H:ℝ→ℝ→ℝ≥0∞:=fun x y=>∫⁻z in X∩F⁻¹'(physicalBand M x y),(ρ z)^2
    H a t+H t b≤H a b:=by
  let U:=X∩F⁻¹'(physicalBand M a t)
  let W:=X∩F⁻¹'(physicalBand M t b)
  have hU:IsOpen U:=hX.inter ((physicalBand_open M a t).preimage hF)
  have hW:IsOpen W:=hX.inter ((physicalBand_open M t b).preimage hF)
  have hDis:Disjoint U W:=Set.disjoint_left.2 fun z hz hw=>not_lt_of_ge hw.2.1.le hz.2.2
  have hSub:U∪W⊆X∩F⁻¹'(physicalBand M a b):=by
    intro z hz
    rcases hz with hz|hz
    · exact ⟨hz.1,hz.2.1,hz.2.2.trans htb⟩
    · exact ⟨hz.1,hat.trans hz.2.1,hz.2.2⟩
  change (∫⁻z in U,(ρ z)^2)+(∫⁻z in W,(ρ z)^2)≤_
  rw [←lintegral_union hW.measurableSet hDis]
  exact lintegral_mono_set hSub

end GeneralMultibrot.ActualDrachFiniteHeightSplit
