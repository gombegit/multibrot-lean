/-
Private general-degree Multibrot. Geometry behind DL embedded core:
an actual marked strip rectangle's interior-right side is bounded by
the corresponding true crosscut and touches the real line only in the
actual ordinary interval between its two marked ends. No LC of any
physical compact set is needed.
-/
module
public import GeneralMultibrot.ActualDLOrderedStrip
public import GeneralMultibrot.CanonicalAlternatingCrosscuts
public import GeneralMultibrot.ActualDLFarArcs

@[expose] public section
open Set Filter Topology Metric Complex Function MeasureTheory unitInterval Bornology
open scoped ENNReal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S bx_pt)
open GeneralMultibrot.CanonicalIdeal (simple_halfplane_crosscut_jordan)
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.ActualDLOrderedStrip
open GeneralMultibrot.ActualDLVerticalMeasure
open GeneralMultibrot.ActualDLSeriesMetric (PhysicalRect)
open GeneralMultibrot.ParametricWidth GeneralMultibrot.RectangularTrimming
noncomputable section
namespace GeneralMultibrot.ActualDLCoreGeometry
set_option maxHeartbeats 2600000

variable {h u v K:ℝ}{Q q:ℂ→ℂ}{X Y:ℝ→ℝ}

/-- The true right side of a vertical leaf in the strip. -/
def rightOf (h s:ℝ)(Q:ℂ→ℂ):Set ℂ:={z|z∈S h∧s<(Q z).re}

lemma _root_.GeneralMultibrot.ActualDLOrderedStrip.WaveRect.qi (H:WaveRect h u v K Q q X Y):InjOn q (Bx K):=by
  intro z hz w hw he
  rw [←H.rect.right z hz,he,H.rect.right w hw]

lemma rightOf_preconnected (H:WaveRect h u v K Q q X Y){s:ℝ}(hs:s∈Ioo 0 K):
    IsPreconnected (rightOf h s Q):=by
  let C:=Ioo s K ×ℂ Ioo (0:ℝ) 1
  have hC:C⊆Bx K:=fun z hz=>⟨⟨hs.1.trans hz.1.1,hz.1.2⟩,hz.2⟩
  have hconn:IsPreconnected C:=(((convex_Ioo _ _).linear_preimage reLm).inter
    ((convex_Ioo _ _).linear_preimage imLm)).isPreconnected
  have he:q '' C=rightOf h s Q:=by
    ext z;constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨H.rect.qm (hC hw),by rw [H.rect.right _ (hC hw)];exact hw.1.1⟩
    · rintro ⟨hz,hz'⟩
      refine ⟨Q z,⟨⟨hz',(H.rect.Qm hz).1.2⟩,(H.rect.Qm hz).2⟩,H.rect.inv z hz⟩
  rw [←he]
  exact hconn.image q (H.rect.qd.continuousOn.mono hC)

/-- Compact completed actual conformal leaf in the strip, with
the exact two ordinary labels. -/
theorem actual_wave_leaf_path (H:WaveRect h u v K Q q X Y){s:ℝ}(hs:s∈Ioo 0 K):
    ∃α:Path (X s:ℂ) (Y s:ℂ),Injective α∧
      ∀t∈Ioo (0:unitInterval) 1,α t=q (line s t)∧α t∈S h:=by
  have hxy:X s<Y s:=(H.Xmem hs).2.trans (H.order.trans (H.Ymem hs).1)
  let f:=q ∘ line s
  have fd:DifferentiableOn ℝ f Ipar:=(H.rect.qd.restrictScalars ℝ).comp
    (line_d s).differentiableOn (line_maps hs)
  let F:=TauCeti.extendIoo (0:ℝ) 1 (X s:ℂ) (Y s:ℂ) f
  have Fc:ContinuousOn F (Icc (0:ℝ) 1):=TauCeti.continuousOn_Icc_extendIoo fd.continuousOn (H.Xlim s hs) (H.Ylim s hs)
  let α:Path (X s:ℂ) (Y s:ℂ):={
    toContinuousMap:=⟨fun t=>F t,continuousOn_iff_continuous_domRestrict.mp Fc⟩
    source':=TauCeti.extendIoo_apply_of_le_left le_rfl
    target':=TauCeti.extendIoo_apply_of_left_lt_of_right_le one_pos le_rfl}
  have hα(t:unitInterval)(ht:t∈Ioo (0:unitInterval) 1):α t=q (line s t)∧α t∈S h:=by
    have he:α t=q (line s t):=TauCeti.extendIoo_apply_of_mem_Ioo ht
    exact ⟨he,he.symm ▸ H.rect.qm (line_maps hs ht)⟩
  refine ⟨α,?_,hα⟩
  intro a b he
  by_cases ha0:a=0
  · subst a
    by_cases hb0:b=0
    · exact hb0.symm
    · by_cases hb1:b=1
      · subst b;rw [α.source,α.target] at he
        exact False.elim (hxy.ne (ofReal_injective he))
      · have hB:=(hα b ⟨lt_of_le_of_ne b.2.1 (Ne.symm hb0),lt_of_le_of_ne b.2.2 hb1⟩).2.1
        rw [←he,α.source,ofReal_im] at hB
        exact False.elim (lt_irrefl _ hB)
  · by_cases ha1:a=1
    · subst a
      by_cases hb1:b=1
      · exact hb1.symm
      · by_cases hb0:b=0
        · subst b;rw [α.source,α.target] at he
          exact False.elim (hxy.ne (ofReal_injective he).symm)
        · have hB:=(hα b ⟨lt_of_le_of_ne b.2.1 (Ne.symm hb0),lt_of_le_of_ne b.2.2 hb1⟩).2.1
          rw [←he,α.target,ofReal_im] at hB
          exact False.elim (lt_irrefl _ hB)
    · have ha:a∈Ioo (0:unitInterval) 1:=⟨lt_of_le_of_ne a.2.1 (Ne.symm ha0),lt_of_le_of_ne a.2.2 ha1⟩
      by_cases hb0:b=0
      · subst b;have hA:=(hα a ha).2.1;rw [he,α.source,ofReal_im] at hA
        exact False.elim (lt_irrefl _ hA)
      · by_cases hb1:b=1
        · subst b;have hA:=(hα a ha).2.1;rw [he,α.target,ofReal_im] at hA
          exact False.elim (lt_irrefl _ hA)
        · have hb:b∈Ioo (0:unitInterval) 1:=⟨lt_of_le_of_ne b.2.1 (Ne.symm hb0),lt_of_le_of_ne b.2.2 hb1⟩
          rw [(hα a ha).1,(hα b hb).1] at he
          have ee:=H.qi (line_maps hs ha) (line_maps hs hb) he
          exact Subtype.ext (by simpa [line] using congrArg im ee)

/-- Every real point in the closure of the true right-hand side
belongs to the ordinary finite interval between the leaf ends.
Proof uses the actual Jordan crosscut plus its real segment. -/
theorem actual_rightOf_real_closure (H:WaveRect h u v K Q q X Y)
    {s:ℝ}(hs:s∈Ioo 0 K){r:ℝ}(hr:(r:ℂ)∈closure (rightOf h s Q)):
    r∈Icc (X s) (Y s):=by
  have hxy:X s<Y s:=(H.Xmem hs).2.trans (H.order.trans (H.Ymem hs).1)
  obtain ⟨α,αi,hα⟩:=actual_wave_leaf_path H hs
  obtain ⟨J,hJ,hJsub,hJseg⟩:=simple_halfplane_crosscut_jordan hxy α αi (fun t ht=>(hα t ht).2.1)
  let D:=TauCeti.filledHull J\J
  let O:=(TauCeti.filledHull J)ᶜ
  let HP:Set ℂ:={z|0≤z.im}
  have hJH:J⊆HP:=by
    intro z hz
    rcases hJsub hz with ⟨t,rfl⟩|⟨x,hx,rfl⟩
    · by_cases h0:t=0
      · subst t;rw [α.source];simp [HP]
      · by_cases h1:t=1
        · subst t;rw [α.target];simp [HP]
        · exact (hα t ⟨lt_of_le_of_ne t.2.1 (Ne.symm h0),lt_of_le_of_ne t.2.2 h1⟩).2.1.le
    · simp [HP]
  have hHc:IsPreconnected HPᶜ:=by
    have he:HPᶜ={z:ℂ|z.im<0}:=by ext z;change (¬0≤z.im)↔z.im<0;exact not_le
    rw [he];exact ((convex_Iio (0:ℝ)).linear_preimage imLm).isPreconnected
  have hHb:¬IsBounded HPᶜ:=by
    intro hb
    obtain ⟨M,hM⟩:=hb.exists_norm_le
    let z:ℂ:=((-|M|-1:ℝ):ℂ)*Complex.I
    have hz:z∈HPᶜ:=by change ¬0≤z.im;dsimp [z];simp only [Complex.im_ofReal_mul,Complex.I_im,mul_one];linarith [abs_nonneg M]
    have he:=hM z hz
    dsimp [z] at he
    rw [norm_mul,norm_real,norm_I,mul_one,Real.norm_eq_abs,abs_of_nonpos (by linarith [abs_nonneg M]:-|M|-1≤0)] at he
    linarith [le_abs_self M]
  have hHull:TauCeti.filledHull J⊆HP:=(TauCeti.filledHull_mono hJH).trans (TauCeti.filledHull_eq_self hHc hHb).le
  have hDo:IsOpen D:=hJ.isClosed.isOpen_filledHull_sdiff
  have hOo:IsOpen O:=hJ.isClosed.isClosed_filledHull.isOpen_compl
  have hDH:∀z∈D,0<z.im:=by
    intro z hz
    have hzH:0≤z.im:=hHull hz.1
    by_contra! h
    have hzi:z.im=0:=le_antisymm h hzH
    obtain ⟨δ,hδ,hδD⟩:=Metric.isOpen_iff.mp hDo z hz
    let w:=z-((δ/2:ℝ):ℂ)*Complex.I
    have hw:w∈ball z δ:=by
      rw [mem_ball,dist_eq_norm,show w-z=-((δ/2:ℝ):ℂ)*Complex.I by dsimp [w];ring,norm_mul,norm_neg,norm_real,
        Real.norm_of_nonneg (half_pos hδ).le,norm_I,mul_one]
      linarith
    have hW:0≤w.im:=hHull (hδD hw).1
    dsimp [w] at hW;rw [Complex.im_ofReal_mul,Complex.I_im,mul_one,hzi] at hW
    linarith
  have hOut:Jᶜ⊆D∪O:=fun z hz=>by
    by_cases he:z∈TauCeti.filledHull J
    · exact Or.inl ⟨he,hz⟩
    · exact Or.inr he
  have hDis:Disjoint D O:=disjoint_left.mpr fun z hz ho=>ho hz.1
  let R:=rightOf h s Q
  have hRJ:R⊆Jᶜ:=by
    intro z hz hzJ
    rcases hJsub hzJ with ⟨t,he⟩|⟨x,hx,he⟩
    · by_cases ht0:t=0
      · subst t;rw [α.source] at he
        have h:=hz.1.1;rw [←he,ofReal_im] at h;exact lt_irrefl _ h
      · by_cases ht1:t=1
        · subst t;rw [α.target] at he
          have h:=hz.1.1;rw [←he,ofReal_im] at h;exact lt_irrefl _ h
        · have ht:t∈Ioo (0:unitInterval) 1:=⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),lt_of_le_of_ne t.2.2 ht1⟩
          have hz':s<(Q z).re:=hz.2
          rw [←he,(hα t ht).1,H.rect.right _ (line_maps hs ht)] at hz'
          simpa [line] using hz'
    · have h:=hz.1.1;rw [←he,ofReal_im] at h;exact lt_irrefl _ h
  let t:=(s+K)/2
  have ht:t∈Ioo s K:=by dsimp [t];constructor <;> linarith [hs.2]
  have htK:t∈Ioo 0 K:=⟨hs.1.trans ht.1,ht.2⟩
  have hX:X t∈Ioo (X s) (Y s):=⟨H.Xmono hs htK ht.1,(H.Xmem htK).2.trans (H.order.trans (H.Ymem hs).1)⟩
  have hXt:(X t:ℂ)∉range α:=by
    rintro ⟨z,hz⟩
    by_cases hz0:z=0
    · subst z;rw [α.source] at hz;exact hX.1.ne (ofReal_injective hz)
    · by_cases hz1:z=1
      · subst z;rw [α.target] at hz;exact hX.2.ne (ofReal_injective hz).symm
      · have hh:=(hα z ⟨lt_of_le_of_ne z.2.1 (Ne.symm hz0),lt_of_le_of_ne z.2.2 hz1⟩).2.1
        rw [hz,ofReal_im] at hh;exact lt_irrefl _ hh
  obtain ⟨δ,hδ,hδα⟩:=Metric.isOpen_iff.mp (isCompact_range α.continuous).isClosed.isOpen_compl _ hXt
  let B:=ball (X t:ℂ) δ∩{z|0<z.im}
  have hBc:IsPreconnected B:=((convex_ball _ _).inter ((convex_Ioi (0:ℝ)).linear_preimage imLm)).isPreconnected
  have hBJ:B⊆Jᶜ:=by
    intro z hz hzJ
    rcases hJsub hzJ with h|⟨x,hx,rfl⟩
    · exact hδα hz.1 h
    · have hh:=hz.2;change 0<((x:ℝ):ℂ).im at hh;rw [ofReal_im] at hh;exact lt_irrefl _ hh
  have hXtJ:(X t:ℂ)∈J:=hJseg ⟨_,Ioo_subset_Icc_self hX,rfl⟩
  have hXtD:(X t:ℂ)∈frontier D:=hJ.frontier_filledHull_sdiff.symm ▸ hXtJ
  obtain ⟨z,hzδ,hzD⟩:=mem_closure_iff_nhds.mp hXtD.1 (ball _ δ) (ball_mem_nhds _ hδ)
  have hBD:B⊆D:=hBc.subset_left_of_subset_union hDo hOo hDis (hBJ.trans hOut) ⟨z,⟨hzδ,hDH z hzD⟩,hzD⟩
  have hNear:= (H.Xlim t htK).eventually (ball_mem_nhds _ hδ)
  have hEv:∀ᶠ y:ℝ in 𝓝[>] 0,y∈Ioo (0:ℝ) 1:=Ioo_mem_nhdsGT one_pos
  obtain ⟨y,hy,hBall⟩:∃y∈Ioo (0:ℝ) 1,(q ∘ line t) y∈ball (X t:ℂ) δ:=(hEv.and hNear).exists
  have hR:q (line t y)∈R:=⟨H.rect.qm (line_maps htK hy),by rw [H.rect.right _ (line_maps htK hy)];simpa [line] using ht.1⟩
  have hZ:q (line t y)∈D:=hBD ⟨hBall,(H.rect.qm (line_maps htK hy)).1⟩
  have hRD:R⊆D:=(rightOf_preconnected H hs).subset_left_of_subset_union hDo hOo hDis (hRJ.trans hOut)
    ⟨_,hR,hZ⟩
  have hRH:closure R⊆TauCeti.filledHull J:=
    hJ.isClosed.isClosed_filledHull.closure_subset_iff.mpr (hRD.trans sdiff_subset)
  have hrJ:(r:ℂ)∈J:=by
    by_contra hn
    have hPos:=hDH (r:ℂ) ⟨hRH hr,hn⟩
    simpa using hPos
  rcases hJsub hrJ with ⟨z,hz⟩|⟨x,hx,he⟩
  · by_cases hz0:z=0
    · subst z;rw [α.source] at hz
      rw [←ofReal_injective hz];exact ⟨le_rfl,hxy.le⟩
    · by_cases hz1:z=1
      · subst z;rw [α.target] at hz
        rw [←ofReal_injective hz];exact ⟨hxy.le,le_rfl⟩
      · have hh:=(hα z ⟨lt_of_le_of_ne z.2.1 (Ne.symm hz0),lt_of_le_of_ne z.2.2 hz1⟩).2.1
        rw [hz,ofReal_im] at hh;exact False.elim (lt_irrefl _ hh)
  · rw [←ofReal_injective he];exact hx

/-- Past width three, each genuine leaf's ordinary span is strictly
less than one. This uses the actual width of a selected collection
of vertical conformal leaves, not a symbolic arc cardinality. -/
theorem actual_core_span_lt_one (H:WaveRect h u v K Q q X Y)
    {s:ℝ}(hs:s∈Ioo 0 K)(h3:3<s):Y s-X s<1:=by
  by_contra! hBig
  let A:=Ioo (0:ℝ) s
  have hA:A⊆Ioo 0 K:=fun t ht=>⟨ht.1,ht.2.trans hs.2⟩
  let Γ:=leafFamily H.rect.qd A hA
  have hW:width volume Γ=ENNReal.ofReal s:=by
    rw [actual_smooth_leaf_width H.rect.qd H.qi A hA measurableSet_Ioo]
    change volume (Ioo (0:ℝ) s)=_
    rw [Real.volume_Ioo,sub_zero]
  have hFar:width volume Γ≤3:=by
    refine ActualDLFarArcs.actual_physical_far_arc_width (h:=h) (P:=id) (x₀:=v-1) (r:=1) one_pos
      differentiableOn_id (fun z _=>by simp) Γ ?_
    intro γ hγ
    obtain ⟨t,ht,htK,rfl⟩:=hγ
    let g:=q ∘ line t
    have gd:DifferentiableOn ℝ g Ipar:=(H.rect.qd.restrictScalars ℝ).comp
      (line_d t).differentiableOn (line_maps htK)
    have gm:MapsTo g Ipar (S h):=H.rect.qm.comp (line_maps htK)
    refine ⟨g,gd,gm,?_,X t,Y t,?_,?_,Or.inl ⟨H.Xlim t htK,H.Ylim t htK⟩⟩
    · simp [g]
    · have hx:=H.Xmem htK
      exact ⟨hx.1.le,by linarith [hx.2,H.order]⟩
    · have hx:=H.Xmono htK hs ht.2
      have hy:=H.Yanti htK hs ht.2
      exact (show (1:ℝ)≤Y t-X t by linarith).trans (le_abs_self _)
  rw [hW] at hFar
  have hh:ENNReal.ofReal s≤ENNReal.ofReal (3:ℝ):=by simpa using hFar
  exact h3.not_ge ((ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp hh)

end GeneralMultibrot.ActualDLCoreGeometry
