/-
Private general-degree Multibrot AL S4. Construct all actual analytic
sheets of a genuine marked physical rectangle and count the sheets
whose actual low end approaches the selected compact fine island.
The local degree is a genuine marked strip degree, not the total
coarse sheet count. This also supplies the exact correspondence at
one actual analytic leaf before the whole-rectangle coherence lemma.
-/
module
public import GeneralMultibrot.ActualFineRectangleLifts
public import GeneralMultibrot.ActualFinePeripheralSheetCensus
public import GeneralMultibrot.ActualRectangleEndCoherence
public import GeneralMultibrot.FoliatedRectangleFlow

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot.ActualFineRectangleLifts GeneralMultibrot.ActualFinePeripheralSheetCensus
open GeneralMultibrot.ActualRectangleEndCoherence GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalIdeal GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualFineRectangleEndCount
set_option maxHeartbeats 1800000

/-- Physical end approach expressed in real rectangle height. -/
def lowEndApproach (L:ℂ→ℂ)(x:ℝ)(K:Set ℂ):Prop:=
  ∀O∈𝓝ˢ K,∃ε>(0:ℝ),∀y∈Ioo (0:ℝ) ε,L ((x:ℂ)+(y:ℂ)*Complex.I)∈O

/-- Every genuine positive canonical rectangle has its full analytic
sheet family, with the exact number of sheets at a selected actual
lift lower-end determined by the local degree e. -/
theorem actual_complete_rectangle_local_end_count {X Y K:Set ℂ}{N:Filter ℂ}
    {P Q T R F θ:ℂ→ℂ}{h k:ℝ}{e:ℤ}(he:0<e)
    (A:UniversalEnd X (𝓝ˢ K) θ P h)(B:AF Y N Q k)
    (hX:IsOpen X)(Fd:DifferentiableOn ℂ F X)(Fn:∀z∈X,deriv F z≠0)
    (Fm:MapsTo F X Y)(Fc:IsCoveringMap Fm.restrict)
    (Rd:DifferentiableOn ℂ R (S k))(Tm:MapsTo T (S h) (S k))(Rm:MapsTo R (S k) (S h))
    (RT:∀z∈S h,R (T z)=z)(TR:∀z∈S k,T (R z)=z)
    (Te:∀z∈S h,Q (T z)=F (P z))(Re:∀z∈S k,F (P (R z))=Q z)
    (Tp:∀z∈S h,T (z+1)=T z+e)
    (Tlow:∀ε>0,∃δ>0,∀z∈S h,z.im<δ→(T z).im<ε)
    (Rlow:∀ε>0,∃δ>0,∀z∈S k,z.im<δ→(R z).im<ε)
    {W:ℝ}{q:ℂ→ℂ}(qd:DifferentiableOn ℂ q (Bx W))(qm:MapsTo q (Bx W) Y)(qi:InjOn q (Bx W))
    {m:ℕ}(hFib:∀y∈Y,{z:ℂ|z∈X∧F z=y}.Finite∧{z:ℂ|z∈X∧F z=y}.ncard=m)
    {x:ℝ}(hx:x∈Ioo 0 W){J₀ J₁:Set ℝ}(α:ProperIdealPath k 0 k J₀ J₁)
    (hα:∀t:I,t∈Ioo (0:I) 1→Q (α.path t)=q ((x:ℂ)+(t.val:ℂ)*Complex.I)):
    ∃L:Fin m→ℂ→ℂ,
      (∀j,DifferentiableOn ℂ (L j) (Bx W)∧MapsTo (L j) (Bx W) X∧InjOn (L j) (Bx W)∧
        ∀z∈Bx W,F (L j z)=q z)∧
      (∀i j,i≠j→Disjoint (L i '' Bx W) (L j '' Bx W))∧
      (⋃j,L j '' Bx W)=X∩F⁻¹'(q '' Bx W)∧
      {j:Fin m|lowEndApproach (L j) x K}.ncard=e.toNat:=by
  classical
  let z:ℝ→ℂ:=fun t=>(x:ℂ)+(t:ℂ)*Complex.I
  have hz:∀t∈Ioo (0:ℝ) 1,z t∈Bx W:=by
    intro t ht
    change (z t).re∈Ioo 0 W∧(z t).im∈Ioo 0 1
    simpa [z] using And.intro hx ht
  have hzo:z (1/2)∈Bx W:=hz (1/2:ℝ) (by norm_num)
  have hBconv:Convex ℝ (Bx W):=((convex_Ioo 0 W).linear_preimage Complex.reLm).inter ((convex_Ioo 0 1).linear_preimage Complex.imLm)
  obtain ⟨L,hL,hDis,hFull⟩:=actual_complete_rectangle_sheet_family (isOpen_Bx _) hBconv hX Fd Fn Fm Fc qd qm qi hzo
    (hFib _ (qm hzo)).1 (hFib _ (qm hzo)).2
  let l:Fin m→J→X:=fun j t=>⟨L j (z t.1.val),(hL j).2.1 (hz _ t.2)⟩
  have hc(i:Fin m):Continuous (l i):=by
    have hzC:Continuous (fun t:J=>z t.1.val):=(by continuity : Continuous (z:ℝ→ℂ)).comp (continuous_subtype_val.comp continuous_subtype_val)
    exact ((hL i).1.continuousOn.comp_continuous hzC (fun t=>hz _ t.2)).subtype_mk _
  have hF(i:Fin m)(t:J):F (l i t)=Q (α.path t.1):=(hL i).2.2.2 _ (hz _ t.2) |>.trans (hα _ t.2).symm
  have hInj(t:J):Injective (fun j=>l j t):=by
    intro i j heq
    by_contra hne
    exact disjoint_left.mp (hDis i j hne) (mem_image_of_mem _ (hz _ t.2))
      ⟨z t.1.val,hz _ t.2,(congrArg Subtype.val heq).symm⟩
  have hAll(t:J)(v:X)(hv:F v=Q (α.path t.1)):∃j:Fin m,l j t=v:=by
    have vM:(v:ℂ)∈X∩F⁻¹'(q '' Bx W):=⟨v.2,⟨z t.1.val,hz _ t.2,(hα _ t.2).symm.trans hv.symm⟩⟩
    obtain ⟨j,u,hu,heq⟩:=mem_iUnion.mp (hFull.symm ▸ vM)
    have hq:q u=q (z t.1.val):=((hL j).2.2.2 u hu).symm.trans ((congrArg F heq).trans (hv.trans (hα _ t.2)))
    have hu':u=z t.1.val:=qi hu (hz _ t.2) hq
    exact ⟨j,Subtype.ext (by change L j (z t.1.val)=(v:ℂ);rw [←hu'];exact heq)⟩
  have hCount:=actual_fine_peripheral_sheet_census he A B Fm Fc Rd Tm Rm RT TR Te Re Tp Tlow Rlow α l hc hF hInj hAll
  have hSame:{j:Fin m|lowEndApproach (L j) x K}={j:Fin m|approaches (K:=K) (l j)}:=by
    ext j;constructor
    · intro h O hO
      obtain ⟨ε,hε,hL₀⟩:=h O hO
      exact ⟨ε,hε,fun t ht=>hL₀ _ ⟨t.2.1,ht⟩⟩
    · intro h O hO
      obtain ⟨ε,hε,hL₀⟩:=h O hO
      refine ⟨min ε 1,lt_min hε one_pos,?_⟩
      intro y hy
      let t:I:=⟨y,hy.1.le,(hy.2.trans_le (min_le_right _ _)).le⟩
      exact hL₀ ⟨t,hy.1,hy.2.trans_le (min_le_right _ _)⟩ (hy.2.trans_le (min_le_left _ _))
  exact ⟨L,hL,hDis,hFull,hSame.symm ▸ hCount⟩


/-- For a genuine analytic rectangle sheet of a proper filled return,
its low end label is a whole-rectangle assertion. Full within-chart
ideal approach (not continuity of a Julia boundary) supplies the
uniform compact horizontal approach used by physical properness. -/
theorem actual_single_leaf_end_iff_whole_rectangle {D D' K K₁ K₂:Set ℂ}{F:ℂ→ℂ}
    (hD':IsOpen D')(Fm:MapsTo F D D')(hProp:IsProperMap Fm.restrict)
    (hK:K⊆D')(hC₁:IsCompact K₁)(hC₂:IsCompact K₂)(h12:Disjoint K₁ K₂)
    (hPre:D∩F⁻¹'K⊆K₁∪K₂){W:ℝ}{L q:ℂ→ℂ}
    (Lc:ContinuousOn L (Bx W))(Lm:MapsTo L (Bx W) D)
    (hRel:∀z∈Bx W,F (L z)=q z)
    (hPoint:∀x∈Ioo 0 W,∀O∈𝓝ˢ K,q⁻¹'O∈𝓝[Bx W] (x:ℂ))
    {x₀:ℝ}(hx₀:x₀∈Ioo 0 W):lowEndApproach L x₀ K₁↔∀x∈Ioo 0 W,lowEndApproach L x K₁:=by
  constructor
  · intro h₀ x hx
    let a:=min x₀ x;let b:=max x₀ x
    have hI:Icc a b⊆Ioo 0 W:=by
      intro v hv
      exact ⟨(lt_min hx₀.1 hx.1).trans_le hv.1,hv.2.trans_lt (max_lt hx₀.2 hx.2)⟩
    have ha₀:x₀∈Icc a b:=⟨min_le_left _ _,le_max_left _ _⟩
    have ha:x∈Icc a b:=⟨min_le_right _ _,le_max_right _ _⟩
    let u:ℝ×ℝ→ℂ:=fun z=>(z.1:ℂ)+(z.2:ℂ)*Complex.I
    have hu:Continuous u:=by unfold u;fun_prop
    have hum:MapsTo u (Icc a b×ˢIoo 0 1) (Bx W):=by
      rintro ⟨v,y⟩ ⟨hv,hy⟩
      change (u (v,y)).re∈Ioo 0 W∧(u (v,y)).im∈Ioo 0 1
      simpa [u] using And.intro (hI hv) hy
    have hc:ContinuousOn (L∘u) (Icc a b×ˢIoo 0 1):=Lc.comp hu.continuousOn hum
    have hLm:MapsTo (L∘u) (Icc a b×ˢIoo 0 1) D:=Lm.comp hum
    have hEq:∀v∈Icc a b,∀y∈Ioo 0 1,F ((L∘u) (v,y))=(q∘u) (v,y):=fun v hv y hy=>hRel _ (hum (show (v,y)∈Icc a b×ˢIoo 0 1 from ⟨hv,hy⟩))
    have hP:∀v∈Icc a b,∀O∈𝓝ˢ K,{z|(q∘u) z∈O}∈𝓝[Icc a b×ˢIoo 0 1] (v,0):=by
      intro v hv O hO
      have hT:Tendsto u (𝓝[Icc a b×ˢIoo 0 1] (v,0)) (𝓝[Bx W] (v:ℂ)):=by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono fun z hz=>hum hz⟩
        simpa [u] using (hu.continuousAt (x:=(v,(0:ℝ)))).tendsto.mono_left nhdsWithin_le_nhds
      exact hT (hPoint v (hI hv) O hO)
    have hTarget:=actual_uniform_low_rectangle_from_pointwise hP
    have hStart:∀O∈𝓝ˢ K₁,∃ε>0,∀y∈Ioo 0 ε,(L∘u) (x₀,y)∈O:=h₀
    exact actual_rectangle_sheet_same_low_island hD' Fm hProp hK hC₁ hC₂ h12 hPre ha₀ hc hLm hEq hTarget hStart x ha
  · intro h;exact h x₀ hx₀

/-- Counting the sheets at any one actual interior vertical leaf is
therefore exactly counting full rectangle-sheet end incidences. -/
theorem actual_same_rectangle_sheet_count {m:ℕ}{D D' K K₁ K₂:Set ℂ}{F:ℂ→ℂ}
    (hD':IsOpen D')(Fm:MapsTo F D D')(hProp:IsProperMap Fm.restrict)
    (hK:K⊆D')(hC₁:IsCompact K₁)(hC₂:IsCompact K₂)(h12:Disjoint K₁ K₂)
    (hPre:D∩F⁻¹'K⊆K₁∪K₂){W:ℝ}{L:Fin m→ℂ→ℂ}{q:ℂ→ℂ}
    (Lc:∀j,ContinuousOn (L j) (Bx W))(Lm:∀j,MapsTo (L j) (Bx W) D)
    (hRel:∀j z,z∈Bx W→F (L j z)=q z)
    (hPoint:∀x∈Ioo 0 W,∀O∈𝓝ˢ K,q⁻¹'O∈𝓝[Bx W] (x:ℂ))
    {x₀:ℝ}(hx₀:x₀∈Ioo 0 W):
    {j:Fin m|∀x∈Ioo 0 W,lowEndApproach (L j) x K₁}.ncard=
      {j:Fin m|lowEndApproach (L j) x₀ K₁}.ncard:=by
  congr 1
  ext j
  exact (actual_single_leaf_end_iff_whole_rectangle hD' Fm hProp hK hC₁ hC₂ h12 hPre
    (Lc j) (Lm j) (hRel j) hPoint hx₀).symm

end GeneralMultibrot.ActualFineRectangleEndCount
