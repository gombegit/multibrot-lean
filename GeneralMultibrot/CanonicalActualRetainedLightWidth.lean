/-
Private general-degree Multibrot AL5.3(b). The actual light curves
of one true retained flower class have total physical width bounded
uniformly in the full flower width. Both corner families have one
common metric each, including infinitely many possible winding
endpoint intervals. Only the actual centrally incident interval
pairs remain; their exact normalized side codes give at most
9*b^2 light classes. No bounded total winding hypothesis.
-/
module
public import GeneralMultibrot.CanonicalActualCornerPhysicalWidth
public import GeneralMultibrot.CanonicalPeriodicSideCount
public import GeneralMultibrot.CanonicalTrimmedSideIncidence

@[expose] public section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped ENNReal Real Classical
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualCornerPhysicalWidth
open GeneralMultibrot.ParametricWidth
open GeneralMultibrot.RectangularTrimming (smoothCurve)
noncomputable section
namespace GeneralMultibrot.CanonicalActualRetainedLightWidth
set_option maxHeartbeats 2400000
local notation "Ipar" => Ioo (0:ℝ) 1

theorem actual_width_union_le (Γ Δ:Set (Curve Ipar ℂ)):
    width volume (Γ∪Δ)≤width volume Γ+width volume Δ:=by
  let F:Bool→Set (Curve Ipar ℂ):=fun b=>if b then Γ else Δ
  have hU:Γ∪Δ=⋃b,F b:=by
    ext γ;constructor
    · rintro (h|h)
      · exact mem_iUnion.mpr ⟨true,by simpa [F] using h⟩
      · exact mem_iUnion.mpr ⟨false,by simpa [F] using h⟩
    · intro h
      obtain ⟨b,hb⟩:=mem_iUnion.mp h
      cases b
      · exact Or.inr (by simpa [F] using hb)
      · exact Or.inl (by simpa [F] using hb)
  rw [hU]
  exact (actual_width_finite_iUnion_le volume F).trans_eq (by
    rw [Fintype.sum_bool];simp [F,add_comm])

/-- Exact bound for an arbitrary selected family of actual light
marked paths in ONE actual retained flower class. The predicate σ
specifies the genuinely light marked interval pairs; hSmall is
the individual light-class W≤5 established by its physical
marked rectangle. The count of intervals meeting the central
rectangle and both corner budgets are conclusions, not premises. -/
theorem actual_one_retained_light_width {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    {H:Sys Y N P h}{a:Arc P h}(M:MarkedFlower H a){b:ℕ}
    (l u l' u':Fin b→ℝ)(hlen:∀i,u i-l i≤1)(hlen':∀i,u' i-l' i≤1)
    (σ:(Fin b×ℤ)→(Fin b×ℤ)→Prop)(Γ:Set (Curve Ipar ℂ))
    (hΓ:∀γ∈Γ,∃i j,σ i j∧SmoothMarkedSide (H:=H) a (l i.1+i.2) (u i.1+i.2)
      (l' j.1+j.2) (u' j.1+j.2) γ)
    (hSmall:∀i j,σ i j→width volume
      {γ|SmoothMarkedSide (H:=H) a (l i.1+i.2) (u i.1+i.2) (l' j.1+j.2) (u' j.1+j.2) γ}≤5):
    width volume Γ≤(6:ℝ≥0∞)+45*(b:ℝ≥0∞)^2:=by
  classical
  let TL:Set ℝ:={x|M.lower x∈Ioo 1 (M.R.W-1)}
  let TR:Set ℝ:={x|M.upper x∈Ioo 1 (M.R.W-1)}
  let V:Type:={ij:(Fin b×ℤ)×(Fin b×ℤ) // SideValid l u TL ij.1∧SideValid l' u' TR ij.2∧σ ij.1 ij.2}
  obtain ⟨cL,hL⟩:=exists_side_code (T:=TL) hlen (fun x hx y hy=>M.lowerTurn x y hx hy)
  obtain ⟨cR,hR⟩:=exists_side_code (T:=TR) hlen' (fun x hx y hy=>M.upperTurn x y hx hy)
  let C:V→(Fin b×Fin 3)×(Fin b×Fin 3):=fun j=>(cL j.val.1,cR j.val.2)
  have hC:Injective C:=by
    intro i j hij;apply Subtype.ext
    exact Prod.ext (hL i.prop.1 j.prop.1 (congrArg Prod.fst hij)) (hR i.prop.2.1 j.prop.2.1 (congrArg Prod.snd hij))
  haveI:Finite V:=Finite.of_injective C hC
  letI:Fintype V:=Fintype.ofFinite _
  have hCard:Fintype.card V≤9*b^2:=by
    have hh:=Fintype.card_le_of_injective C hC
    simp only [Fintype.card_prod,Fintype.card_fin] at hh
    nlinarith
  let Γc:V→Set (Curve Ipar ℂ):=fun ij=>{γ|SmoothMarkedSide (H:=H) a
    (l ij.val.1.1+ij.val.1.2) (u ij.val.1.1+ij.val.1.2)
    (l' ij.val.2.1+ij.val.2.2) (u' ij.val.2.1+ij.val.2.2) γ}
  let corner (right:Bool):Set (Curve Ipar ℂ):={γ|∃(f:ℝ→ℂ)(fd:DifferentiableOn ℝ f Ipar)
    (fm:MapsTo f Ipar (S (h a.e))),γ=smoothCurve (P a.e∘f) ((H.af a.e).diff.continuousOn.comp fd.continuousOn fm)∧
    ∃x y:ℝ,Tendsto f (𝓝[>] 0) (𝓝 (x:ℂ))∧Tendsto (a.T∘f) (𝓝[<] 1) (𝓝 (y:ℂ))∧
      (if right then M.R.W-1≤M.lower x∨M.R.W-1≤M.upper y else M.lower x≤1∨M.upper y≤1)}
  have hCorner (r:Bool):width volume (corner r)≤3:=actual_physical_corner_half_width M r _ (fun γ hγ=>hγ)
  have hSub:Γ⊆corner false∪corner true∪⋃j,Γc j:=by
    intro γ hγ
    obtain ⟨i,j,hσ,f,fd,fm,hf,⟨x,hx,hxL⟩,⟨y,hy,hyL⟩⟩:=hΓ γ hγ
    by_cases hLo:M.lower x≤1∨M.upper y≤1
    · exact Or.inl (Or.inl ⟨f,fd,fm,hf,x,y,hxL,hyL,by simpa using hLo⟩)
    · by_cases hHi:M.R.W-1≤M.lower x∨M.R.W-1≤M.upper y
      · exact Or.inl (Or.inr ⟨f,fd,fm,hf,x,y,hxL,hyL,by simpa using hHi⟩)
      · push_neg at hLo hHi
        have hTL:SideValid l u TL i:=⟨x,⟨hLo.1,hHi.1⟩,hx⟩
        have hTR:SideValid l' u' TR j:=⟨y,⟨hLo.2,hHi.2⟩,hy⟩
        let k:V:=⟨(i,j),hTL,hTR,hσ⟩
        exact Or.inr (mem_iUnion.mpr ⟨k,f,fd,fm,hf,⟨x,hx,hxL⟩,⟨y,hy,hyL⟩⟩)
  refine (actual_width_mono hSub).trans ((actual_width_union_le _ _).trans ?_)
  have hCorners:width volume (corner false∪corner true)≤6:=
    (actual_width_union_le _ _).trans ((add_le_add (hCorner false) (hCorner true)).trans_eq (by norm_num))
  have hCentral:width volume (⋃j,Γc j)≤∑j:V,5:=
    (actual_width_finite_iUnion_le volume Γc).trans (Finset.sum_le_sum (fun j _=>hSmall _ _ j.prop.2.2))
  have hCentral':width volume (⋃j,Γc j)≤45*(b:ℝ≥0∞)^2:=by
    refine hCentral.trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hh:(Fintype.card V:ℝ≥0∞)≤(9*b^2:ℕ):=by exact_mod_cast hCard
    calc
      (Fintype.card V:ℝ≥0∞)*5≤((9*b^2:ℕ):ℝ≥0∞)*5:=mul_le_mul_left hh _
      _=45*(b:ℝ≥0∞)^2:=by push_cast;ring
  exact add_le_add hCorners hCentral'

end GeneralMultibrot.CanonicalActualRetainedLightWidth
