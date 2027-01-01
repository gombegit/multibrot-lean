/- Exact metric tests for the same retained physical family. Each
coarse path is the literal affine restriction of its physical leaf;
its whole interval may pass through younger filled disks, but remains
inside the true physical outer measured domain. One fixed density
for the reference Arc tests *every* compact HomU occurrence, with no
uniform auxiliary radius and with the actual flow velocity. -/
module
public import GeneralMultibrot.ActualPrimitiveRegisteredMetric
@[expose] public section
noncomputable section
open Set Function Topology Filter Metric MeasureTheory ENNReal
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveCanonicalProperClass GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.RouteArcCount GeneralMultibrot.PrimitiveKahnSource
open GeneralMultibrot.ActualPrimitiveRadialTailRecovery (J I₀)
open GeneralMultibrot.ActualPrimitiveSpliceHomotopyRecovery (disk broad)
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap
open GeneralMultibrot.ActualPrimitiveRegisteredProject GeneralMultibrot.ActualPrimitiveRegisteredMetric
open GeneralMultibrot.ActualPrimitiveRegisterRawProject
open GeneralMultibrot.ActualPrimitiveAttachedClassMetric
open GeneralMultibrot.FoliatedRectangleFlow (Flow)
namespace GeneralMultibrot.ActualPrimitiveRetainedMetricFamily
set_option maxHeartbeats 4600000
structure TimeCell (raw:C(I₀,ℂ))(g:ℝ→ℂ)(U:Set ℂ) where
  l:ℝ
  r:ℝ
  positive:0<l
  ordered:l<r
  below:r<1
  raw_eq:∀z:I₀,raw z=g (l+(z:ℝ)*(r-l))
  raw_range:range raw⊆U
namespace TimeCell
variable {raw:C(I₀,ℂ)}{g:ℝ→ℂ}{U:Set ℂ}(T:TimeCell raw g U)
theorem time_sub:Ioo T.l T.r⊆Ioo (0:ℝ) 1:=fun y hy=>⟨T.positive.trans hy.1,hy.2.trans T.below⟩
theorem inside (y:ℝ)(hy:y∈Ioo T.l T.r):g y∈U:=by
  let z:I₀:=⟨(y-T.l)/(T.r-T.l),div_nonneg (sub_nonneg.2 hy.1.le) (sub_pos.2 T.ordered).le,
    (div_le_one (sub_pos.2 T.ordered)).2 (sub_le_sub_right hy.2.le _)⟩
  have he:T.l+(z:ℝ)*(T.r-T.l)=y:=by change T.l+(y-T.l)/(T.r-T.l)*(T.r-T.l)=y;rw [div_mul_cancel₀ _ (sub_ne_zero.2 T.ordered.ne')];ring
  have h:=T.raw_range (mem_range_self z)
  rw [T.raw_eq,he] at h
  exact h
end TimeCell
variable {F G:ℂ→ℂ}{K L:Set ℂ}{P:PartTower F K}{Q:PartTower G L}
variable {M:MarkedParts F G K L P Q}{V:Set ℂ}{κ:ℝ}
variable {Λ:Type}{N:ℕ}{Ret:Set Λ}{len:ℕ→Λ→ℕ}{seg:ℕ→Λ→ℕ→C(I₀,ℂ)}
variable (Reg:Registry M V κ N Ret len seg)(g:Λ→ℝ→ℂ)(U:Set ℂ)
structure Family where
  level:∀t(ht:t≤N),MetricLevel M V κ t (Reg.level t ht)
  cell:∀t(ht:t≤N) l(hl:l∈Ret) n(hn:n<len t l),MetricCell M V κ t (Reg.level t ht) (level t ht)
    (seg t l n) (Reg.source t ht l hl n hn)
  time:∀t(ht:t≤N) l(hl:l∈Ret) n(hn:n<len t l),TimeCell (cell t ht l hl n hn).raw.raw (g l) U
  ordered:∀t(ht:t≤N) l(hl:l∈Ret) n n'(hn:n<len t l)(hn':n'<len t l),n<n'→
    (time t ht l hl n hn).r≤(time t ht l hl n' hn').l
variable {Reg g U}(A:Family Reg g U)
namespace Family
def piece(t:ℕ)(l:Λ)(n:ℕ):Set ℝ:=by
  classical
  exact if h:t≤N∧l∈Ret∧n<len t l then Ioo (A.time t h.1 l h.2.1 n h.2.2).l (A.time t h.1 l h.2.1 n h.2.2).r else ∅
theorem piece_eq(t:ℕ)(ht:t≤N)(l:Λ)(hl:l∈Ret)(n:ℕ)(hn:n<len t l):
    A.piece t l n=Ioo (A.time t ht l hl n hn).l (A.time t ht l hl n hn).r:=by
  classical
  unfold piece;rw [dif_pos ⟨ht,hl,hn⟩]
theorem piece_meas(t:ℕ)(l:Λ)(n:ℕ):MeasurableSet (A.piece t l n):=by
  classical
  unfold piece;split_ifs
  · exact measurableSet_Ioo
  · exact MeasurableSet.empty
theorem piece_sub(t:ℕ)(l:Λ)(n:ℕ):A.piece t l n⊆Ioo (0:ℝ) 1:=by
  classical
  unfold piece;split_ifs with h
  · exact TimeCell.time_sub (A.time t h.1 l h.2.1 n h.2.2)
  · exact empty_subset _
theorem piece_disj(t:ℕ)(l:Λ)(n n':ℕ)(hn:n<len t l)(hn':n'<len t l)(hne:n≠n'):
    Disjoint (A.piece t l n) (A.piece t l n'):=by
  classical
  by_cases h:t≤N∧l∈Ret
  · rw [A.piece_eq t h.1 l h.2 n hn,A.piece_eq t h.1 l h.2 n' hn']
    apply disjoint_left.2;intro y hy hy'
    rcases lt_or_gt_of_ne hne with hlt|hlt
    · exact not_lt_of_ge (A.ordered t h.1 l h.2 n n' hn hn' hlt) (hy'.1.trans hy.2)
    · exact not_lt_of_ge (A.ordered t h.1 l h.2 n' n hn' hn hlt) (hy.1.trans hy'.2)
  · have he:A.piece t l n=∅:=by
      unfold piece;rw [dif_neg fun hh=>h ⟨hh.1,hh.2.1⟩]
    rw [he];simp
end Family
variable [MeasurableSpace Λ]{μ:Measure Λ}{AN:Measure ℂ}{κ₀:ℝ≥0∞}(Fflow:Flow μ AN κ₀)(hAN:AN≤volume)
variable (hSmooth:∀l,DifferentiableOn ℝ (g l) (Ioo (0:ℝ) 1))
variable (hPos:∀(l:Λ)(y:ℝ),y∈Ioo (0:ℝ) 1 → g l y∈U → Fflow.pos (l,y)=g l y)
variable (hVel:∀(l:Λ)(y:ℝ),y∈Ioo (0:ℝ) 1 → g l y∈U → Fflow.speed (l,y)=‖deriv (g l) y‖ₑ)
include hAN hSmooth hPos hVel in
theorem actual_same_retained_metric_test:
    ∀t(ht:t≤N) l(hl:l∈Ret) n(hn:n<len t l),∃ρ:ℂ→ℝ≥0∞,Measurable ρ∧
      (∫⁻z,ρ z^2 ∂AN)≤ENNReal.ofReal (1.1*(Reg.weight t l n+2)+1)∧
      ∀l'∈Ret,∀n'<len t l',HomU (⋃i,disk (Reg.level t ht).E i) (seg t l' n') (seg t l n)→
        1≤Fflow.len ρ l' (A.piece t l' n'):=by
  intro t ht l hl n hn
  let C:=Reg.level t ht
  let D:=A.level t ht
  let S₀:=Reg.source t ht l hl n hn
  let p:=A.cell t ht l hl n hn
  obtain ⟨ρ,hρ,hArea,hTest⟩:=actual_attached_class_flow_metric C.atlas.H C.atlas.lowPlan.low S₀.arc S₀.rectangle
    C.atlas.lowPlan.small Fflow hAN
  have hW:max S₀.arc.wid 2=Reg.weight t l n+2:=by
    rw [Reg.weight_eq t ht l hl n hn]
    change max S₀.arc.wid 2=max 0 (S₀.arc.wid-2)+2
    by_cases he:S₀.arc.wid≤2
    · rw [max_eq_right he,max_eq_left (sub_nonpos.2 he),zero_add]
    · have he':2≤S₀.arc.wid:=le_of_lt (not_le.1 he)
      rw [max_eq_left he',max_eq_right (sub_nonneg.2 he')];ring
  refine ⟨ρ,hρ,hArea.trans (ENNReal.ofReal_le_ofReal ?_),?_⟩
  · rw [hW];linarith
  · intro l' hl' n' hn' hHom
    let S':=Reg.source t ht l' hl' n' hn'
    let q:=A.cell t ht l' hl' n' hn'
    let T:=A.time t ht l' hl' n' hn'
    obtain ⟨B,hB₀,hB₁,hMiddle⟩:=actual_metric_pair_marked_path M V κ t C D (seg t l n) S₀ p (seg t l' n') S' q hHom
    have hDiff:∀y∈Ioo T.l T.r,HasDerivAt (g l') (deriv (g l') y) y:=fun y hy=>
      ((hSmooth l' y (T.time_sub hy)).differentiableAt (isOpen_Ioo.mem_nhds (T.time_sub hy))).hasDerivAt
    have hP:∀y∈Ioo T.l T.r,Fflow.pos (l',y)=g l' y:=fun y hy=>hPos l' y (T.time_sub hy) (T.inside y hy)
    have hV:∀y∈Ioo T.l T.r,Fflow.speed (l',y)=‖deriv (g l') y‖ₑ:=fun y hy=>hVel l' y (T.time_sub hy) (T.inside y hy)
    have hPiece:Ioo T.l T.r⊆A.piece t l' n':=by rw [A.piece_eq t ht l' hl' n' hn']
    exact hTest l' B q.raw.raw T.l T.r T.ordered hB₀ hB₁ hMiddle (g l') (deriv (g l')) T.raw_eq hDiff hP hV _ hPiece
end GeneralMultibrot.ActualPrimitiveRetainedMetricFamily
#print axioms GeneralMultibrot.ActualPrimitiveRetainedMetricFamily.actual_same_retained_metric_test
