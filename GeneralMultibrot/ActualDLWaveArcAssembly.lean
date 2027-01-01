/-
Private general-degree Multibrot. Actual DL bad-arc and two-wave
assembly in genuine local-degree strip coordinates. The geometric
extraction of the two marked preimage excursions is kept explicit;
all length/area and width penalties are derived from their true
physical smooth curve data.
-/
module
public import GeneralMultibrot.ActualDLNearWidth
public import GeneralMultibrot.ActualDLBadTrim
public import GeneralMultibrot.ActualDLCorePair
public import GeneralMultibrot.CanonicalActualRetainedLightWidth

@[expose] public section
open Set Filter Topology Complex Function MeasureTheory
open scoped ENNReal
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal (ev_lo ev_hi smoothCurve_eqOn)
open GeneralMultibrot.ActualDLOrderedStrip
open GeneralMultibrot.ActualDLFarDyadic GeneralMultibrot.ActualDLNearWidth
open GeneralMultibrot.ActualDLBadTrim GeneralMultibrot.ActualDLCorePair
open GeneralMultibrot.ActualDLEmbeddedCore (add_real_strip)
open GeneralMultibrot.CanonicalActualRetainedLightWidth (actual_width_union_le)
noncomputable section
namespace GeneralMultibrot.ActualDLWaveArcAssembly
set_option maxHeartbeats 3000000
abbrev Ipar:=Ioo (0:ℝ) 1

/-- Actual selected physical curve has this marked smooth strip
lift. The extent bound is in a genuine local covering period,
bounded by 2^m, and not a bound on a global polynomial iterate. -/
structure ArcLift {h:ℝ}{P:ℂ→ℂ}(Pd:DifferentiableOn ℂ P (S h))
    (u v:ℝ)(m:ℕ)(γ:Curve Ipar ℂ) where
  g:ℝ→ℂ
  gd:DifferentiableOn ℝ g Ipar
  gm:MapsTo g Ipar (S h)
  eq_curve:γ=smoothCurve (P ∘ g) (Pd.continuousOn.comp gd.continuousOn gm)
  x:ℝ
  y:ℝ
  lx:x≤u
  ry:v≤y
  span:y-x≤2^m
  start:Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ))
  finish:Tendsto g (𝓝[<] (1:ℝ)) (𝓝 (y:ℂ))

namespace ArcLift
variable {h u v:ℝ}{m:ℕ}{P:ℂ→ℂ}{Pd:DifferentiableOn ℂ P (S h)}{γ:Curve Ipar ℂ}
def Good (A:ArcLift Pd u v m γ)(Q:ℂ→ℂ):Prop:=
  A.x∈Ioo (v-1) u∧A.y∈Ioo v (u+1)∧∀t∈Ipar,5<(Q (A.g t)).re
lemma hasEnds (A:ArcLift Pd u v m γ):HasEnds Pd γ A.x A.y:=
  ⟨A.g,A.gd,A.gm,A.eq_curve,A.start,A.finish⟩
end ArcLift

def badFamily {h:ℝ}{P:ℂ→ℂ}(Pd:DifferentiableOn ℂ P (S h))
    (u v:ℝ)(m:ℕ)(Q:ℂ→ℂ):Set (Curve Ipar ℂ):=
  {γ|∃A:ArcLift Pd u v m γ,¬A.Good Q}

variable {h u v K:ℝ}{Q q P:ℂ→ℂ}{X Y:ℝ→ℝ}

/-- All physical bad arcs over one fixed marked side have total
width ≤6m+6 (far dyadic + true corner null + left-six window).
Only the actual dip or far/corner mark is used. -/
theorem actual_bad_arc_width (H:WaveRect h u v K Q q X Y)
    (Pd:DifferentiableOn ℂ P (S h))(Pn:∀z∈S h,deriv P z≠0)(m:ℕ):
    width volume (badFamily Pd u v m Q)≤6*(m:ℝ≥0∞)+6:=by
  let A:=farFamily Pd u v m
  let B:=cornerFamily Pd u v
  let C:Set (Curve Ipar ℂ):={γ|∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar (S h)),
      γ=smoothCurve (P ∘ g) (Pd.continuousOn.comp gd.continuousOn gm)∧
      (∃x∈Ioo (v-1) u,Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)))∧
      (∃y∈Ioo v (u+1),Tendsto g (𝓝[<] (1:ℝ)) (𝓝 (y:ℂ)))∧
      (∃t∈Ipar,(Q (g t)).re≤5)}
  have hA:=actual_far_dyadic_width Pd Pn H.order m
  have hB:=actual_corner_width_zero Pd Pn H.order
  have hC:=actual_bad_near_trim_width H Pd Pn C (fun _ h=>h)
  have hSub:badFamily Pd u v m Q⊆(A∪B)∪C:=by
    intro γ hγ
    obtain ⟨L,hbad⟩:=hγ
    by_cases hl:v-1≤L.x
    · by_cases hr:L.y≤u+1
      · by_cases hxy:L.x∈Ioo (v-1) u∧L.y∈Ioo v (u+1)
        · have hHit:∃t∈Ipar,(Q (L.g t)).re≤5:=by
            by_contra! hn
            exact hbad ⟨hxy.1,hxy.2,hn⟩
          exact Or.inr ⟨L.g,L.gd,L.gm,L.eq_curve,⟨L.x,hxy.1,L.start⟩,⟨L.y,hxy.2,L.finish⟩,hHit⟩
        · exact Or.inl (Or.inr (actual_closed_corner_member Pd ⟨hl,L.lx⟩ ⟨L.ry,hr⟩ L.hasEnds hxy))
      · exact Or.inl (Or.inl ⟨L.x,L.y,L.lx,L.ry,L.span,Or.inr (lt_of_not_ge hr),L.hasEnds⟩)
    · exact Or.inl (Or.inl ⟨L.x,L.y,L.lx,L.ry,L.span,Or.inl (lt_of_not_ge hl),L.hasEnds⟩)
  refine (actual_width_mono hSub).trans ((actual_width_union_le _ _).trans
    (add_le_add ((actual_width_union_le _ _).trans ?_) hC))
  exact (add_le_add hA hB.le).trans_eq (add_zero _)

/-- Physical W1 for a family whose every path contains at least
one actual subcurve from the comparison family. -/
theorem actual_subcurve_family_mono {Γ Δ:Set (Curve Ipar ℂ)}
    (h:∀γ∈Γ,∃δ∈Δ,Subcurve γ δ):width volume Γ≤width volume Δ:=by
  unfold width at ⊢
  refine le_iInf fun ρ=>?_
  apply width_le_area
  refine ⟨ρ.prop.1,?_⟩
  intro γ hγ
  obtain ⟨δ,hδ,hsub⟩:=h γ hγ
  exact (ρ.prop.2 δ hδ).trans (subcurve_length_le hsub ρ.prop.1)

def shiftProj (P:ℂ→ℂ)(j:ℤ):ℂ→ℂ:=fun z=>P (z+(j:ℂ))

lemma shiftProj_diff (Pd:DifferentiableOn ℂ P (S h))(j:ℤ):
    DifferentiableOn ℂ (shiftProj P j) (S h):=
  Pd.comp (by fun_prop) (fun z hz=>by exact_mod_cast add_real_strip hz (j:ℝ))

lemma shiftProj_ne (Pd:DifferentiableOn ℂ P (S h))(Pn:∀z∈S h,deriv P z≠0)(j:ℤ):
    ∀z∈S h,deriv (shiftProj P j) z≠0:=by
  intro z hz
  have hm:z+(j:ℂ)∈S h:=by exact_mod_cast add_real_strip hz (j:ℝ)
  have haj:HasDerivAt (fun z:ℂ=>z+(j:ℂ)) 1 z:=(hasDerivAt_id z).add_const _
  have hd:=((Pd.differentiableAt ((isOpen_S h).mem_nhds hm)).hasDerivAt.comp z haj).deriv
  change deriv (shiftProj P j) z=deriv P (z+(j:ℂ))*1 at hd
  rw [hd,mul_one];exact Pn _ hm

/-- Good normalized marked side witness supplies a genuine shifted
physical arc with actual base-roof approach and true embedded core
confinement, for the two-core energy estimate. -/
theorem good_shifted_arc (H:WaveRect h u v K Q q X Y)
    (Pd:DifferentiableOn ℂ P (S h))(j:ℤ)(m:ℕ){γ:Curve Ipar ℂ}
    (L:ArcLift (shiftProj_diff Pd j) u v m γ)(hGood:L.Good Q):
    ∃(g:ℝ→ℂ)(gd:DifferentiableOn ℝ g Ipar)(gm:MapsTo g Ipar (S h)),
      γ=smoothCurve (P ∘ g) (Pd.continuousOn.comp gd.continuousOn gm)∧
      (∀t>0,∃s∈Ipar,(shiftQ Q j (g s)).im<t)∧
      (∀t<1,∃s∈Ipar,t<(shiftQ Q j (g s)).im)∧
      (∀t∈Ipar,4<(shiftQ Q j (g t)).re):=by
  let g:ℝ→ℂ:=fun t=>L.g t+(j:ℂ)
  have gd:DifferentiableOn ℝ g Ipar:=L.gd.add_const _
  have gm:MapsTo g Ipar (S h):=fun t ht=>by exact_mod_cast add_real_strip (L.gm ht) (j:ℝ)
  have he:EqOn (shiftProj P j ∘ L.g) (P ∘ g) Ipar:=fun _ _=>rfl
  have hCoord:∀t,shiftQ Q j (g t)=Q (L.g t):=fun t=>by simp [shiftQ,g]
  have hLo:=(H.low _ hGood.1).comp (tendsto_nhdsWithin_iff.mpr
    ⟨L.start,(show ∀ᶠ t:ℝ in 𝓝[>] (0:ℝ),t∈Ipar from Ioo_mem_nhdsGT one_pos).mono (fun t ht=>L.gm ht)⟩)
  have hHi:=(H.high _ hGood.2.1).comp (tendsto_nhdsWithin_iff.mpr
    ⟨L.finish,(show ∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),t∈Ipar from Ioo_mem_nhdsLT one_pos).mono (fun t ht=>L.gm ht)⟩)
  refine ⟨g,gd,gm,L.eq_curve.trans (smoothCurve_eqOn he),?_,?_,?_⟩
  · intro t ht;obtain ⟨s,hs,h⟩:=(ev_lo hLo).1 t ht
    exact ⟨s,hs,by rw [hCoord];exact h⟩
  · intro t ht;obtain ⟨s,hs,h⟩:=(ev_hi hHi).2 t ht
    exact ⟨s,hs,by rw [hCoord];exact h⟩
  · intro t ht;rw [hCoord];exact (show (4:ℝ)<5 by norm_num).trans (hGood.2.2 t ht)

/-- Physical wave lemma from genuine marked decomposition. The
geometric data is the actual two fixed distinct preimage classes
of the local degree-D cover, and the actual parent smooth arcs
containing marked subcurves (or an escaping/vertical family). The
width inequality is derived, without any scalar wave hypothesis. -/
theorem actual_wave_width_from_marked_arcs (H:WaveRect h u v K Q q X Y)(hK:5<K)
    (D:ℕ){j k:ℤ}(hjk:∀n:ℤ,j-k≠n*(D:ℤ))
    (Pd:DifferentiableOn ℂ P (S h))(Pn:∀z∈S h,deriv P z≠0)
    (hFib:∀z∈S h,∀w∈S h,P z=P w→∃n:ℤ,w=z+((n*(D:ℤ):ℤ):ℂ))
    (m:ℕ)(Γ E:Set (Curve Ipar ℂ)){W:ℝ}(hW:0≤W)
    (hEscape:width volume E≤ENNReal.ofReal ((D:ℝ)*W))
    (hLower:ENNReal.ofReal (K-4)≤width volume Γ)
    (hDecomp:∀γ∈Γ,γ∈E∨
      ∃δ₁ δ₂:Curve Ipar ℂ,Subcurve γ δ₁∧Subcurve γ δ₂∧
        Nonempty (ArcLift (shiftProj_diff Pd j) u v m δ₁)∧
        Nonempty (ArcLift (shiftProj_diff Pd k) u v m δ₂)):
    K≤2*(D:ℝ)*W+24*(m:ℝ)+52:=by
  classical
  let B₁:Set (Curve Ipar ℂ):={γ|∃δ∈badFamily (shiftProj_diff Pd j) u v m Q,Subcurve γ δ}
  let B₂:Set (Curve Ipar ℂ):={γ|∃δ∈badFamily (shiftProj_diff Pd k) u v m Q,Subcurve γ δ}
  let G:Set (Curve Ipar ℂ):={γ|∃δ₁ δ₂:Curve Ipar ℂ,Subcurve γ δ₁∧Subcurve γ δ₂∧
    (∃L:ArcLift (shiftProj_diff Pd j) u v m δ₁,L.Good Q)∧
    (∃L:ArcLift (shiftProj_diff Pd k) u v m δ₂,L.Good Q)}
  have hB₁:width volume B₁≤6*(m:ℝ≥0∞)+6:=
    (actual_subcurve_family_mono (fun _ h=>h)).trans (actual_bad_arc_width H _ (shiftProj_ne Pd Pn j) m)
  have hB₂:width volume B₂≤6*(m:ℝ≥0∞)+6:=
    (actual_subcurve_family_mono (fun _ h=>h)).trans (actual_bad_arc_width H _ (shiftProj_ne Pd Pn k) m)
  have hG:width volume G≤ENNReal.ofReal (K-4)/2:=by
    refine actual_two_good_core_width H (by linarith) D hjk Pd Pn hFib G ?_
    intro γ hγ
    obtain ⟨δ₁,δ₂,hsub₁,hsub₂,⟨L₁,hg₁⟩,⟨L₂,hg₂⟩⟩:=hγ
    obtain ⟨g₁,d₁,m₁,e₁,l₁,r₁,c₁⟩:=good_shifted_arc H Pd j m L₁ hg₁
    obtain ⟨g₂,d₂,m₂,e₂,l₂,r₂,c₂⟩:=good_shifted_arc H Pd k m L₂ hg₂
    exact ⟨g₁,g₂,d₁,d₂,m₁,m₂,e₁ ▸ hsub₁,e₂ ▸ hsub₂,l₁,r₁,c₁,l₂,r₂,c₂⟩
  have hSub:Γ⊆(E∪(B₁∪B₂))∪G:=by
    intro γ hγ
    rcases hDecomp γ hγ with h|⟨δ₁,δ₂,hs₁,hs₂,⟨L₁⟩,⟨L₂⟩⟩
    · exact Or.inl (Or.inl h)
    · by_cases hg₁:L₁.Good Q
      · by_cases hg₂:L₂.Good Q
        · exact Or.inr ⟨δ₁,δ₂,hs₁,hs₂,⟨L₁,hg₁⟩,⟨L₂,hg₂⟩⟩
        · exact Or.inl (Or.inr (Or.inr ⟨δ₂,⟨L₂,hg₂⟩,hs₂⟩))
      · exact Or.inl (Or.inr (Or.inl ⟨δ₁,⟨L₁,hg₁⟩,hs₁⟩))
  have hUpper:width volume Γ≤ENNReal.ofReal ((D:ℝ)*W)+
      ((6*(m:ℝ≥0∞)+6)+(6*(m:ℝ≥0∞)+6))+ENNReal.ofReal (K-4)/2:=
    (actual_width_mono hSub).trans ((actual_width_union_le _ _).trans (add_le_add
      ((actual_width_union_le _ _).trans (add_le_add hEscape
        ((actual_width_union_le _ _).trans (add_le_add hB₁ hB₂)))) hG))
  have hReal:K-4≤(D:ℝ)*W+((6*(m:ℝ)+6)+(6*(m:ℝ)+6))+(K-4)/2:=by
    have he:=hLower.trans hUpper
    have h0:0≤K-4:=by linarith
    have hD0:0≤(D:ℝ)*W:=by positivity
    have hB0:0≤6*(m:ℝ)+6:=by positivity
    have eB:ENNReal.ofReal (6*(m:ℝ)+6)=6*(m:ℝ≥0∞)+6:=by
      rw [ENNReal.ofReal_add (by positivity) (by norm_num),ENNReal.ofReal_mul (by norm_num:0≤(6:ℝ)),
        ENNReal.ofReal_natCast]
      norm_num
    have eG:ENNReal.ofReal ((K-4)/2)=ENNReal.ofReal (K-4)/2:=by
      rw [ENNReal.ofReal_div_of_pos (by norm_num:0<(2:ℝ))]
      norm_num
    simp only [←eB,←eG,←ENNReal.ofReal_add hB0 hB0,
      ←ENNReal.ofReal_add hD0 (add_nonneg hB0 hB0),
      ←ENNReal.ofReal_add (add_nonneg hD0 (add_nonneg hB0 hB0)) (div_nonneg h0 (by norm_num :0≤(2:ℝ)))] at he
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp he
  linarith

end GeneralMultibrot.ActualDLWaveArcAssembly
