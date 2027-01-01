/- Exact literal subcurve composition, including reversed affine
orientation. Measures compose without losing any true length. -/
module
public import GeneralMultibrot.ActualAffineSmoothSubcurve

@[expose] public section
open Set Filter Topology Function MeasureTheory
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 900000
local notation "Ipar" => Ioo (0:ℝ) 1

theorem actual_subcurve_refl (γ:Curve Ipar ℂ):Subcurve γ γ:=by
  refine ⟨ContinuousMap.id _,?_ ,?_⟩
  · ext t;rfl
  · simpa using (le_rfl:γ.len≤γ.len)

theorem actual_subcurve_chain {γ β δ:Curve Ipar ℂ}(h₁:Subcurve γ β)(h₂:Subcurve β δ):
    Subcurve γ δ:=by
  obtain ⟨a,ha,hA⟩:=h₁
  obtain ⟨b,hb,hB⟩:=h₂
  refine ⟨a.comp b,?_ ,?_⟩
  · rw [hb,ha]
    ext t;rfl
  · change Measure.map (a∘b) δ.len≤γ.len
    rw [←Measure.map_map a.continuous.measurable b.continuous.measurable]
    exact (Measure.map_mono hB a.continuous.measurable).trans hA

theorem actual_reverse_smooth_subcurve {g:ℝ→ℂ}(gd:DifferentiableOn ℝ g Ipar)
    (rd:DifferentiableOn ℝ (fun t:ℝ=>g (1-t)) Ipar):
    Subcurve (smoothCurve g gd.continuousOn) (smoothCurve (fun t:ℝ=>g (1-t)) rd.continuousOn):=by
  have hm:MapsTo (fun t:ℝ=>1+t*(-1)) Ipar Ipar:=by
    intro t ht
    change 0<1+t*(-1)∧1+t*(-1)<1
    constructor <;> linarith [ht.1,ht.2]
  obtain ⟨sd,hS⟩:=GeneralMultibrot.ActualAffineSmoothSubcurve.actual_affine_smooth_subcurve gd
    (p:=1) (a:=-1) (by norm_num) hm
  have he:smoothCurve (fun t:ℝ=>g (1+t*(-1))) sd.continuousOn=
      smoothCurve (fun t:ℝ=>g (1-t)) rd.continuousOn:=
    GeneralMultibrot.CanonicalIdeal.smoothCurve_eqOn (fun t _=>by congr 1;ring)
  exact he ▸ hS

end GeneralMultibrot.ActualDLRealAttachment
