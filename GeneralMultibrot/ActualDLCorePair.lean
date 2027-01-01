/-
Private general-degree Multibrot. Two genuinely distinct preimage
side windows in a local degree-D covering have disjoint actual
physical core supports, and any physical parent curve containing
both good transverse subarcs has at most half the core width.
-/ 
module
public import GeneralMultibrot.ActualDLEmbeddedCore
public import GeneralMultibrot.ActualDLCorePush

@[expose] public section
open Set Filter Topology Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal (vol_Bx')
open GeneralMultibrot.FoliatedRectangleFlow (Bx isOpen_Bx)
open GeneralMultibrot.ActualDLSeriesMetric (PhysicalRect)
open GeneralMultibrot.ActualDLOrderedStrip GeneralMultibrot.ActualDLCoreGeometry
open GeneralMultibrot.ActualDLEmbeddedCore GeneralMultibrot.ActualDLCorePush
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
noncomputable section
namespace GeneralMultibrot.ActualDLCorePair
set_option maxHeartbeats 2100000
abbrev Ipar:=Ioo (0:ℝ) 1
variable {h u v K:ℝ}{Q q P:ℂ→ℂ}{X Y:ℝ→ℝ}

def shiftQ (Q:ℂ→ℂ)(j:ℤ):ℂ→ℂ:=fun z=>Q (z-(j:ℂ))
def shiftq (q:ℂ→ℂ)(j:ℤ):ℂ→ℂ:=fun z=>q z+(j:ℂ)

lemma shifted_rect (H:WaveRect h u v K Q q X Y)(j:ℤ):
    PhysicalRect K (S h) (shiftQ Q j) (shiftq q j):=by
  have hm:MapsTo (fun z:ℂ=>z-(j:ℂ)) (S h) (S h):=fun z hz=>by exact_mod_cast sub_real_strip hz (j:ℝ)
  have hm':MapsTo (fun z:ℂ=>z+(j:ℂ)) (S h) (S h):=fun z hz=>by exact_mod_cast add_real_strip hz (j:ℝ)
  refine ⟨H.rect.pos,H.rect.op,H.rect.Qd.comp (by fun_prop) hm,H.rect.qd.add_const _,H.rect.Qm.comp hm,
    hm'.comp H.rect.qm,?_,?_⟩
  · intro z hz;change q (Q (z-(j:ℂ)))+(j:ℂ)=z
    rw [H.rect.inv _ (hm hz),sub_add_cancel]
  · intro z hz;change Q (q z+(j:ℂ)-(j:ℂ))=z
    rw [add_sub_cancel_right,H.rect.right _ hz]

/-- Distinct actual preimage turns MUST be distinct modulo the
physical covering degree. The two true core supports then have
disjoint physical images, using the embedded-core no-deck-overlap
theorem and the actual exact fiber relation. -/
theorem actual_distinct_core_images (H:WaveRect h u v K Q q X Y)
    (D:ℕ){j k:ℤ}(hjk:∀n:ℤ,j-k≠n*(D:ℤ))
    (hFib:∀z∈S h,∀w∈S h,P z=P w→∃n:ℤ,w=z+((n*(D:ℤ):ℤ):ℂ)):
    Disjoint (P '' (S h∩rightOf h 4 (shiftQ Q j)))
      (P '' (S h∩rightOf h 4 (shiftQ Q k))) := by
  rw [disjoint_left]
  rintro y ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
  obtain ⟨n,hn⟩:=hFib z hz.1 w hw.1 he.symm
  let l:=k-j-n*(D:ℤ)
  have hl:l≠0:=by
    intro e
    apply hjk (-n)
    dsimp [l] at e
    linarith
  have hz':z-(j:ℂ)∈rightOf h 4 Q:=⟨by exact_mod_cast sub_real_strip hz.1 (j:ℝ),hz.2.2⟩
  have hw':w-(k:ℂ)∈rightOf h 4 Q:=⟨by exact_mod_cast sub_real_strip hw.1 (k:ℝ),hw.2.2⟩
  have hEq:z-(j:ℂ)-(l:ℂ)=w-(k:ℂ):=by rw [hn];dsimp [l];push_cast;ring
  exact actual_embedded_core H hl hz' (hEq.symm ▸ hw')

def coreWindow (K:ℝ):Set ℂ:=Ioo 4 K ×ℂ Ioo (0:ℝ) 1

def coreDensity (h K:ℝ)(Q:ℂ→ℂ)(j:ℤ):ℂ→ℝ≥0∞:=
  pulledFlatMetric (S h) (coreWindow K) (shiftQ Q j)

lemma coreWindow_open (K:ℝ):IsOpen (coreWindow K):=isOpen_Ioo.reProdIm isOpen_Ioo

lemma actual_core_density_data (H:WaveRect h u v K Q q X Y)(j:ℤ)(hK:4<K):
    Measurable (coreDensity h K Q j)∧
    (∀z∈S h,z∉rightOf h 4 (shiftQ Q j)→coreDensity h K Q j z=0)∧
    (∫⁻z in S h,(coreDensity h K Q j z)^2)≤ENNReal.ofReal (K-4):=by
  have R:=shifted_rect H j
  refine ⟨pulledFlatMetric_measurable R.op (coreWindow_open K) R.Qd,?_,?_⟩
  · intro z hz hn
    have hN:shiftQ Q j z∉coreWindow K:=fun he=>hn ⟨hz,he.1.1⟩
    simp [coreDensity,pulledFlatMetric,pulledFlatSupport,hN]
  · refine (setLIntegral_le_lintegral _ _).trans_eq ?_
    rw [coreDensity,actual_pulled_flat_area R.op (coreWindow_open K) R.Qd R.Qi (by
      rw [R.Qcov];intro z hz;exact ⟨⟨by linarith [hz.1.1],hz.1.2⟩,hz.2⟩),
      coreWindow,vol_Bx'];simp

/-- Good actual side arc traverses the full height while it stays
past the four-unit true coordinate loss. This is a metric
consequence of its true physical lifted path, not a formal
lamination leaf identifier. -/
theorem actual_good_core_length (H:WaveRect h u v K Q q X Y)(j:ℤ)
    {g:ℝ→ℂ}(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar (S h))
    (hLo:∀t>0,∃s∈Ipar,(shiftQ Q j (g s)).im<t)
    (hHi:∀t<1,∃s∈Ipar,t<(shiftQ Q j (g s)).im)
    (hGood:∀t∈Ipar,4<(shiftQ Q j (g t)).re):
    1≤length (smoothCurve g gd.continuousOn) (coreDensity h K Q j):=by
  have R:=shifted_rect H j
  let G:=shiftQ Q j ∘ g
  have Gd:DifferentiableOn ℝ G Ipar:=(R.Qd.restrictScalars ℝ).comp gd gm
  have Gm:MapsTo G Ipar (Bx K):=R.Qm.comp gm
  rw [coreDensity,actual_pulled_flat_length R.op (coreWindow_open K) R.Qd gd gm]
  apply unit_of_coordinate Gd (coreWindow_open K).measurableSet imCLM abs_im_le_norm (a:=0)
  intro z hz
  obtain ⟨a,ha,ha'⟩:=hLo z hz.1
  obtain ⟨b,hb,hb'⟩:=hHi z (by simpa using hz.2)
  obtain ⟨s,hs,hEq⟩:=isPreconnected_Ioo.intermediate_value ha hb
    (continuous_im.comp_continuousOn Gd.continuousOn) ⟨ha'.le,hb'.le⟩
  exact ⟨s,⟨hs,⟨⟨hGood s hs,(Gm hs).1.2⟩,(Gm hs).2⟩⟩,hEq⟩

/-- Physical parent curves containing the two true separately
marked good subarcs have at most (K−4)/2 total width. -/
theorem actual_two_good_core_width (H:WaveRect h u v K Q q X Y)(hK:4<K)
    (D:ℕ){j k:ℤ}(hjk:∀n:ℤ,j-k≠n*(D:ℤ))
    (Pd:DifferentiableOn ℂ P (S h))(Pn:∀z∈S h,deriv P z≠0)
    (hFib:∀z∈S h,∀w∈S h,P z=P w→∃n:ℤ,w=z+((n*(D:ℤ):ℤ):ℂ))
    (Γ:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γ,∃(g₁ g₂:ℝ→ℂ)(d₁:DifferentiableOn ℝ g₁ Ipar)(d₂:DifferentiableOn ℝ g₂ Ipar)
      (m₁:MapsTo g₁ Ipar (S h))(m₂:MapsTo g₂ Ipar (S h)),
      Subcurve γ (smoothCurve (P ∘ g₁) (Pd.continuousOn.comp d₁.continuousOn m₁))∧
      Subcurve γ (smoothCurve (P ∘ g₂) (Pd.continuousOn.comp d₂.continuousOn m₂))∧
      (∀t>0,∃s∈Ipar,(shiftQ Q j (g₁ s)).im<t)∧
      (∀t<1,∃s∈Ipar,t<(shiftQ Q j (g₁ s)).im)∧
      (∀t∈Ipar,4<(shiftQ Q j (g₁ t)).re)∧
      (∀t>0,∃s∈Ipar,(shiftQ Q k (g₂ s)).im<t)∧
      (∀t<1,∃s∈Ipar,t<(shiftQ Q k (g₂ s)).im)∧
      (∀t∈Ipar,4<(shiftQ Q k (g₂ t)).re)):
    width volume Γ≤ENNReal.ofReal (K-4)/2:=by
  obtain ⟨h₁,o₁,a₁⟩:=actual_core_density_data H j hK
  obtain ⟨h₂,o₂,a₂⟩:=actual_core_density_data H k hK
  refine actual_two_supported_cores (isOpen_S h) Pd Pn _ _ h₁ h₂ o₁ o₂
    (actual_distinct_core_images H D hjk hFib) a₁ a₂ Γ ?_
  intro γ hγ
  obtain ⟨g₁,g₂,d₁,d₂,m₁,m₂,hsub₁,hsub₂,l₁,r₁,g₁',l₂,r₂,g₂'⟩:=hΓ γ hγ
  exact ⟨g₁,g₂,d₁,d₂,m₁,m₂,hsub₁,hsub₂,actual_good_core_length H j d₁ m₁ l₁ r₁ g₁',
    actual_good_core_length H k d₂ m₂ l₂ r₂ g₂'⟩

end GeneralMultibrot.ActualDLCorePair
