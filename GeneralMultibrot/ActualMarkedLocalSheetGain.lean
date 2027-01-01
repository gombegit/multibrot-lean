/-
Private general-degree Multibrot AL S4/8.1/10.1. The SAME actual
complete analytic sheets selected by their genuine lower compact
inverse-island ends provide the unit-gain physical flat densities.
No unrelated choice of sheets between the exact local d^s count
and measured excursion estimate is allowed. The count is supplied
by the actual S4 peripheral theorem; the arbitrary incoming path
chooses exactly one of those counted sheets by actual properness
of the filled return, even in the non-LC case.
-/
module
public import GeneralMultibrot.ActualMarkedFullSheetGain
public import GeneralMultibrot.ActualRectangleSelectedPathEnd
public import GeneralMultibrot.CanonicalFullMarkedFlower

@[expose] public section
open Set Filter Topology Metric Complex Function MeasureTheory
open scoped ENNReal Real
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.FoliatedRectangleFlow GeneralMultibrot.ParametricWidth
open GeneralMultibrot.RectangularTrimming (smoothCurve)
open GeneralMultibrot.ActualMarkedFullSheetGain GeneralMultibrot.ActualFineRectangleEndCount
open GeneralMultibrot.ActualRectangleSelectedPathEnd
noncomputable section
namespace GeneralMultibrot.ActualMarkedLocalSheetGain
set_option maxHeartbeats 2200000
local notation "Ipar"=>Ioo (0:ℝ) 1

theorem actual_marked_selected_local_sheet_gain
    {ι:Type*}{D D' X Y K K₁ K₂:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{a:Arc P h}(M:FullMarkedFlower H a)(hw:5<M.M.R.W)
    (hN:N a.e=𝓝ˢ K){F:ℂ→ℂ}(hX:IsOpen X)(Fd:DifferentiableOn ℂ F X)(Fn:∀z∈X,deriv F z≠0)
    (Fm:MapsTo F X Y)(Fc:IsCoveringMap Fm.restrict)
    (hD':IsOpen D')(GM:MapsTo F D D')(hProp:IsProperMap GM.restrict)(hXD:X⊆D)
    (hK:K⊆D')(hC₁:IsCompact K₁)(hC₂:IsCompact K₂)(h12:Disjoint K₁ K₂)
    (hPre:D∩F⁻¹'K⊆K₁∪K₂)
    {m:ℕ}(Q:Fin m→ℂ→ℂ)
    (hQ:let Z:=Ioo (1:ℝ) (M.M.R.W-1) ×ℂ Ioo 0 1
      ∀j,DifferentiableOn ℂ (Q j) Z∧MapsTo (Q j) Z X∧InjOn (Q j) Z∧
        ∀z∈Z,F (Q j z)=P a.e (M.M.R.Φ z))
    (hFull:let Z:=Ioo (1:ℝ) (M.M.R.W-1) ×ℂ Ioo 0 1
      (⋃j,Q j '' Z)=X∩F⁻¹'((P a.e∘M.M.R.Φ) '' Z))
    {r:ℝ}(hr:r∈Ioo 1 (M.M.R.W-1)){e:ℕ}
    (hCount:{j:Fin m|lowEndApproach (Q j) r K₁}.ncard=e):
    ∃(L:Fin m→ℂ→ℂ)(ρ:Fin m→ℂ→ℝ≥0∞)(V:Finset (Fin m)),
      V.card=e∧(∀j,j∈V↔lowEndApproach (L j) r K₁)∧
      (∀j,DifferentiableOn ℂ (L j) (Bx M.M.R.W)∧MapsTo (L j) (Bx M.M.R.W) X∧
        (∀z∈Bx M.M.R.W,F (L j z)=P a.e (M.M.R.Φ z))∧
        EqOn (L j) (Q j) (Ioo (1:ℝ) (M.M.R.W-1) ×ℂ Ioo 0 1)∧
        Measurable (ρ j)∧(∫⁻z,(ρ j z)^2)=ENNReal.ofReal (M.M.R.W-2)∧
        ∀z∉Q j '' (Ioo (1:ℝ) (M.M.R.W-1) ×ℂ Ioo 0 1),ρ j z=0)∧
      ∀{u g:ℝ→ℂ}(ud:DifferentiableOn ℝ u Ipar)(gd:DifferentiableOn ℝ g Ipar)
        (um:MapsTo u Ipar (Bx M.M.R.W))(gm:MapsTo g Ipar X)
        (hRel:∀t∈Ipar,F (g t)=P a.e (M.M.R.Φ (u t)))
        {x y:ℝ}(hx:x∈Icc 2 (M.M.R.W-2))
        (h0:Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)))
        (h1:Tendsto u (𝓝[<] (1:ℝ)) (𝓝 ((y:ℂ)+I)))
        (hNear:∀O∈𝓝ˢ K₁,g⁻¹'O∈𝓝[>] (0:ℝ)),
      ∃j∈V,(∀t∈Ipar,g t=L j (u t))∧1≤length (smoothCurve g gd.continuousOn) (ρ j):=by
  classical
  obtain ⟨L,ρ,hL,hGain⟩:=actual_complete_sheet_family_unit_gain M.M hw hX Fd Fn Fm Fc Q hQ hFull
  have hEq(j:Fin m):lowEndApproach (L j) r K₁↔lowEndApproach (Q j) r K₁:=by
    have hZ:∀y∈Ioo (0:ℝ) 1,(r:ℂ)+(y:ℂ)*I∈Ioo (1:ℝ) (M.M.R.W-1) ×ℂ Ioo 0 1:=by
      intro y hy
      change (((r:ℂ)+(y:ℂ)*I).re∈Ioo 1 (M.M.R.W-1))∧(((r:ℂ)+(y:ℂ)*I).im∈Ioo 0 1)
      simpa using And.intro hr hy
    constructor <;> intro hA O hO
    · obtain ⟨ε,hε,hA⟩:=hA O hO
      refine ⟨min ε 1,lt_min hε one_pos,fun y hy=>?_⟩
      have hq: L j ((r:ℂ)+(y:ℂ)*I)=Q j ((r:ℂ)+(y:ℂ)*I):=(hL j).2.2.2.1 (hZ y ⟨hy.1,hy.2.trans_le (min_le_right _ _)⟩)
      rw [←hq];exact hA y ⟨hy.1,hy.2.trans_le (min_le_left _ _)⟩
    · obtain ⟨ε,hε,hA⟩:=hA O hO
      refine ⟨min ε 1,lt_min hε one_pos,fun y hy=>?_⟩
      rw [(hL j).2.2.2.1 (hZ y ⟨hy.1,hy.2.trans_le (min_le_right _ _)⟩)]
      exact hA y ⟨hy.1,hy.2.trans_le (min_le_left _ _)⟩
  let V:Finset (Fin m):=Finset.univ.filter (fun j=>lowEndApproach (Q j) r K₁)
  have hV:V.card=e:=by
    have he:↑V={j:Fin m|lowEndApproach (Q j) r K₁}:=by ext j;simp [V]
    rw [←Set.ncard_coe_finset,he,hCount]
  refine ⟨L,ρ,V,hV,(fun j=>by simpa [V] using (hEq j).symm),hL,?_⟩
  intro u g ud gd um gm hRel x y hx h0 h1 hNear
  obtain ⟨j,hPath,hLen⟩:=hGain ud gd um gm hRel hx h0 h1
  have hx':x∈Ioo 0 M.M.R.W:=⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hr':r∈Ioo 0 M.M.R.W:=⟨by linarith [hr.1],by linarith [hr.2]⟩
  have hSelected:=actual_selected_path_end hD' GM hProp hK hC₁ hC₂ h12 hPre
    (hL j).1.continuousOn ((hL j).2.1.mono_right hXD) (hL j).2.2.1
    (fun x hx O hO=>full_marked_physical_low M hx (hN.symm ▸ hO)) um hPath hx' h0 hNear r hr'
  exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hEq j).mp hSelected⟩,hPath,hLen⟩

end GeneralMultibrot.ActualMarkedLocalSheetGain
