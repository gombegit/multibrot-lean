/-
Private general-degree Multibrot. Actual DL all-level wave
amplification from physically decomposed prior arcs of the AL
rectangles. The metric gain, finite union and record implication
are derived together. Obstacle extraction and AL good-lift data
are explicit concrete geometric inputs, not scalar gain axioms.
-/
module
public import GeneralMultibrot.ActualDLPhysicalSide
public import GeneralMultibrot.ActualDLSeriesTail
public import GeneralMultibrot.BoundedWidth

@[expose] public section
open Set Filter Topology Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.ActualDLPhysicalSide
open GeneralMultibrot.ActualDLSeriesMetric
open GeneralMultibrot.ActualDLWaveArcAssembly (actual_subcurve_family_mono)
open GeneralMultibrot.CanonicalActualRetainedLightWidth (actual_width_union_le)
noncomputable section
namespace GeneralMultibrot.ActualDLRecordGain
set_option maxHeartbeats 2000000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Uniform degree/finite-marking constant for the union of all
actual sides and genuine nontrivial crossing paths. -/
def recordConstant (N Dmax m:ℕ)(V:ℝ):ℝ:=(N:ℝ)*sideConstant Dmax m+V

lemma recordConstant_pos (N Dmax m:ℕ){V:ℝ}(hV:0<V):
    0<recordConstant N Dmax m V:=by
  unfold recordConstant
  exact add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) (sideConstant_pos Dmax m).le) hV

/-- Genuine series-prefix family upper bound. Every curve contains
one actual arc from a finite marked physical side, or a real
nontrivial level-crossing family. No additional width claim is
included for the prior curve family. -/
theorem actual_prior_family_width {M:ℝ}(hM:0≤M){V:ℝ}(hV:0≤V)
    {N Dmax m:ℕ}(Γ C:Set (Curve Ipar ℂ))(A:Fin N→Set (Curve Ipar ℂ))
    (hA:∀i,Nonempty (PhysicalSide M Dmax m (A i)))
    (hC:width volume C≤ENNReal.ofReal (V*(M+1)))
    (hΓ:∀γ∈Γ,∃ℓ∈C∪⋃i,A i,Subcurve γ ℓ):
    width volume Γ≤ENNReal.ofReal (recordConstant N Dmax m V*(M+1)):=by
  have hSides:=actual_width_finite_iUnion_le volume A
  have hSide:∀i,width volume (A i)≤ENNReal.ofReal (sideConstant Dmax m*(M+1)):=fun i=>by
    obtain ⟨T⟩:=hA i
    exact actual_one_wave_side_width hM T
  have hSum:width volume (⋃i,A i)≤ENNReal.ofReal ((N:ℝ)*sideConstant Dmax m*(M+1)):=by
    refine hSides.trans ((Finset.sum_le_sum fun i _=>hSide i).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [mul_assoc,ENNReal.ofReal_mul ((show (0:ℝ)≤N by positivity)),ENNReal.ofReal_natCast]
  refine (actual_subcurve_family_mono hΓ).trans ((actual_width_union_le _ _).trans ((add_le_add hC hSum).trans_eq ?_))
  have hz:0≤V*(M+1):=by positivity
  have hNum:0≤(N:ℝ)*sideConstant Dmax m*(M+1):=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sideConstant_pos Dmax m).le) (by linarith)
  rw [←ENNReal.ofReal_add hz hNum]
  congr 1
  unfold recordConstant
  ring

/-- Physical data supplied by the genuine AL/obstacle geometry
at a single record: real embedded marked base-roof rectangle and
large lifted family, true earlier subarc and finite prior-arc
decomposition. No abstract record gain/width bound is a field. -/
structure RecordData (R M δ:ℝ)(N Dmax m:ℕ)(V:ℝ) where
  U:Set ℂ
  Q:ℂ→ℂ
  q:ℂ→ℂ
  rect:PhysicalRect R U Q q
  Γ:Set (Curve Ipar ℂ)
  G:Set (Curve Ipar ℂ)
  large:ENNReal.ofReal ((1-2*δ)*R)≤width volume G
  paths:∀γ∈G,SeriesMetricPath Γ U Q R γ
  C:Set (Curve Ipar ℂ)
  sides:Fin N→Set (Curve Ipar ℂ)
  sideData:∀i,Nonempty (PhysicalSide M Dmax m (sides i))
  crossing:width volume C≤ENNReal.ofReal (V*(M+1))
  prior:∀γ∈Γ,∃ℓ∈C∪⋃i,sides i,Subcurve γ ℓ

/-- The real width of the actual prior family exists finitely
and supplies the reciprocal-loss amplification of the good
physical AL family. -/
theorem actual_record_data_gain {R M δ V:ℝ}{N Dmax m:ℕ}
    (hR:1≤R)(hM:0≤M)(hδ:0<δ)(hδ':δ<1/8)(hV:0≤V)
    (T:RecordData R M δ N Dmax m V):
    ∃W:ℝ,W=(width volume T.Γ).toReal∧
      R/(200*δ)≤W∧W≤recordConstant N Dmax m V*(M+1):=by
  have hLo:=actual_overlapping_series_metric_law T.rect hR (show 0<2*δ by linarith)
    (show 2*δ<1/4 by linarith) T.large T.paths
  rw [show 100*(2*δ)=200*δ by ring] at hLo
  have hHi:=actual_prior_family_width hM hV T.Γ T.C T.sides T.sideData T.crossing T.prior
  have hFin:width volume T.Γ≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top hHi
  have hC:0≤recordConstant N Dmax m V*(M+1):=by
    exact mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sideConstant_pos Dmax m).le) hV) (by linarith)
  have hl:=ENNReal.toReal_mono hFin hLo
  have hu:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hHi
  rw [ENNReal.toReal_ofReal (by positivity)] at hl
  rw [ENNReal.toReal_ofReal hC] at hu
  exact ⟨_,rfl,hl,hu⟩

/-- Actual geometric wave input at a record produces the already
verified numerical WaveBounds, with a constant depending only
on the finite local geometric bounds and not the absolute period,
record index, or loss δ. -/
theorem actual_wave_bounds_from_record_data (d depth N Dmax m:ℕ)
    (w:ℕ→ℝ){n:ℕ}{R δ V:ℝ}(hδ:0<δ)(hδ':δ<1/8)
    (hV:0<V)(hR:6/δ≤R)(hAL:w n/(8*(d:ℝ))≤R)
    (hM:0≤max (w (n-1)+w (n-depth)) (w (n+1)))
    (T:RecordData R (max (w (n-1)+w (n-depth)) (w (n+1))) δ N Dmax m V):
    GeneralMultibrot.BoundedWidth.WaveBounds d depth (recordConstant N Dmax m V) δ w n:=by
  have hR':1≤R:=((le_div_iff₀ hδ).2 (by linarith : 1*δ≤6)).trans hR
  obtain ⟨W,_,hLo,hHi⟩:=actual_record_data_gain hR' hM hδ hδ' hV.le T
  exact ⟨R,W,hR,hAL,hLo,hHi⟩

/-- Uniform all-level implication from the concrete physical
record input, actual all-level exponential GR upper estimate,
and genuine fixed local bounds. The only remaining problem is
to construct RecordData from the actual AL/obstacle markings. -/
theorem actual_width_bounded_from_physical_record (d N Dmax m:ℕ)(hd:2≤d)
    (w:ℕ→ℝ){V B Δ:ℝ}(hV:0<V)(hB:0<B)(hΔ:0<Δ)
    (hnon:∀n,0≤w n)(hGR:∀n,w n≤B*Δ^n)
    (hGeometry:∀δ:ℝ,0<δ→δ<1/8→∃depth:ℕ,1≤depth∧∃K₀:ℝ,
        ∀n:ℕ,0<n→K₀≤w n→(∀i≤n,w i≤w n)→
          ∃R:ℝ,6/δ≤R∧w n/(8*(d:ℝ))≤R∧
            Nonempty (RecordData R (max (w (n-1)+w (n-depth)) (w (n+1))) δ N Dmax m V)):
    ∃K:ℝ,0<K∧∀n,w n<K:=by
  apply GeneralMultibrot.BoundedWidth.bounded_width_from_wave d hd w (recordConstant_pos N Dmax m hV) hB hΔ hGR
  intro δ hδ hδ'
  obtain ⟨depth,hdepth,K₀,hGeo⟩:=hGeometry δ hδ hδ'
  refine ⟨depth,hdepth,K₀,fun n hn hk hrec=>?_⟩
  obtain ⟨R,hR,hAL,⟨W⟩⟩:=hGeo n hn hk hrec
  exact actual_wave_bounds_from_record_data d depth N Dmax m w hδ hδ' hV hR hAL
    ((hnon (n+1)).trans (le_max_right _ _)) W

end GeneralMultibrot.ActualDLRecordGain
