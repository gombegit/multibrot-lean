/-
Private general-degree Multibrot. Complete the avoiding prefix from
its genuine tip-ray hit to the original nonperiodic contact in the
correct actual lifted fan D component. The actual fine-to-coarse lift
is pinned at an original positive point and hence agrees everywhere
on the original fine hop. Both fine terminal marks are in the same
fan side; a compact low rectangle joins them. No assumed connection
between differently chosen lifted components.
-/
module
public import GeneralMultibrot.CanonicalActualFanNoEssential

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal
set_option maxHeartbeats 1800000

/-- Genuine fine lift compared with actual original coarse path:
one actual interior pin forces equality throughout its positive
open interval. -/
theorem actual_original_hop_lift_eq {Y : Set ℂ} {N : Filter ℂ} {Q P T : ℂ→ℂ} {h k : ℝ}
    (B : AF Y N Q k) {J L : Set ℝ} (α : ProperIdealPath h 0 0 J L)
    (coarse : C(I,ℂ)) (Td : DifferentiableOn ℂ T (S h)) (Tm : MapsTo T (S h) (S k))
    (Te : ∀ z∈S h,Q (T z)=P z)
    (hEq : ∀ t∈Ioo (0:I) 1,Q (coarse t)=P (α.path t))
    {v : I} (hv : v∈Ioo (0:I) 1) (hPin : T (α.path v)=coarse v) :
    ∀ t∈Ioo (0:I) 1,T (α.path t)=coarse t :=
  B.uniq isPreconnected_Ioo (Td.continuousOn.comp α.path.continuous.continuousOn α.interior)
    coarse.continuous.continuousOn (Tm.comp α.interior)
    (fun t ht=>(Te _ (α.interior t ht)).trans (hEq t ht).symm) hv hPin

/-- The actual compact segment of a continuous path whose projection
lies in D provides a genuine joined pair in the actual lifted
avoiding domain. -/
theorem actual_join_curve_segment {P : ℂ→ℂ} {h : ℝ} {D : Set ℂ}
    (γ : C(I,ℂ)) {s t : I} (hst : s≤t)
    (hS : ∀ u∈Icc s t,γ u∈S h) (hD : ∀ u∈Icc s t,P (γ u)∈D) :
    JoinedIn (Subtype.val ⁻¹' (P⁻¹' D) : Set (S h))
      ⟨γ s,hS s ⟨le_rfl,hst⟩⟩ ⟨γ t,hS t ⟨hst,le_rfl⟩⟩ := by
  let a : I→I := Icc.convexComb s t
  have ha (u : I) : a u∈Icc s t := ⟨Icc.le_convexComb hst u,Icc.convexComb_le hst u⟩
  let f : I→S h := fun u=>⟨γ (a u),hS _ (ha u)⟩
  have fc : Continuous f := (γ.continuous.comp (Icc.continuous_convexComb s t)).subtype_mk _
  let μ : Path (⟨γ s,hS s ⟨le_rfl,hst⟩⟩:S h) (⟨γ t,hS t ⟨hst,le_rfl⟩⟩:S h) :=
    ⟨⟨f,fc⟩,by apply Subtype.ext;change γ (a 0)=γ s;simp [a],
      by apply Subtype.ext;change γ (a 1)=γ t;simp [a]⟩
  exact ⟨μ,fun u=>hD _ (ha u)⟩

/-- Actual lift of a joined fine pair into the same coarse lifted
avoiding component, retaining its exact endpoints. -/
theorem actual_lift_joined_pair {P Q T : ℂ→ℂ} {h k : ℝ} {D : Set ℂ}
    (Td : DifferentiableOn ℂ T (S h)) (Tm : MapsTo T (S h) (S k))
    (Te : ∀ z∈S h,Q (T z)=P z) {a b : S h}
    (hJoin : JoinedIn (Subtype.val ⁻¹' (P⁻¹' D) : Set (S h)) a b) :
    JoinedIn (Subtype.val ⁻¹' (Q⁻¹' D) : Set (S k)) ⟨T a,Tm a.2⟩ ⟨T b,Tm b.2⟩ := by
  let f : S h→S k := fun z=>⟨T z,Tm z.2⟩
  have fc : Continuous f := (continuousOn_iff_continuous_domRestrict.mp Td.continuousOn).subtype_mk _
  obtain ⟨μ,hμ⟩ := hJoin
  refine ⟨μ.map fc,fun t=>?_⟩
  change Q (T (μ t))∈D
  rw [Te _ (μ t).2]
  exact hμ t

/-- A true proper lower-ending path lies in the common compact low
rectangle at all sufficiently late positive times. -/
lemma actual_late_low_rectangle {h e : ℝ} {J L : Set ℝ}
    (α : ProperIdealPath h e 0 J L) {l u τ : ℝ}
    (hτ : 0<τ) (hx : (α.path 1).re∈Ioo l u) :
    ∀ᶠ t:ℝ in 𝓝[<] (1:ℝ),
      ∃ ht:t∈Ioo (0:ℝ) 1,α.path ⟨t,ht.1.le,ht.2.le⟩∈lowRect l u τ := by
  let αP : Path (α.path 0) (α.path 1) := ⟨α.path,rfl,rfl⟩
  have hL : Tendsto αP.extend (𝓝[<] (1:ℝ)) (𝓝 (α.path 1)) := by
    simpa [Path.extend_one] using ((αP.continuous_extend.continuousAt (x:=(1:ℝ))).tendsto.mono_left
      (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds))
  have hRe := ((continuous_re.tendsto _).comp hL).eventually (Ioo_mem_nhds hx.1 hx.2)
  have hIm := ((continuous_im.tendsto _).comp hL).eventually (gt_mem_nhds (show (α.path 1).im<τ by rw [α.finish.2];exact hτ))
  filter_upwards [hRe,hIm,Ioo_mem_nhdsLT one_pos] with t ha hb ht
  have he : αP.extend t=α.path ⟨t,ht.1.le,ht.2.le⟩ := Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩
  change (αP.extend t).re∈Ioo l u at ha
  change (αP.extend t).im<τ at hb
  rw [he] at ha hb
  exact ⟨ht,⟨⟨ha.1.le,ha.2.le⟩,(α.interior _ ht).1,hb⟩⟩

/-- From a new genuine fan-hop tip intersection to the actual old
nonperiodic contact: construct one joined pair in the SAME lifted
coarse fan D. The common terminal fine marked interval may be any
compact subinterval of the actual nonperiodic fan side. -/
theorem actual_AL_join_prefix_hit_to_contact {Y : Set ℂ} {N : Filter ℂ}
    {P Q T : ℂ→ℂ} {h k : ℝ} (B : AF Y N Q k)
    {J L J' L' : Set ℝ} (α : ProperIdealPath h 0 0 J L)
    (β : ProperIdealPath h 0 0 J' L') (coarse : C(I,ℂ))
    (Td : DifferentiableOn ℂ T (S h)) (Tm : MapsTo T (S h) (S k))
    (Te : ∀ z∈S h,Q (T z)=P z)
    (hEq : ∀ t∈Ioo (0:I) 1,Q (coarse t)=P (α.path t))
    {v : I} (hv : v∈Ioo (0:I) 1) (hPin : T (α.path v)=coarse v)
    {D : Set ℂ} (hD : IsOpen D)
    (hβ : ∀ t∈Ioo (0:I) 1,P (β.path t)∈D)
    (hC : coarse 1∈S k) (hCD : Q (coarse 1)∈D)
    {t : I} (ht : t∈Ioo (0:I) 1)
    {l u τ : ℝ} (hτ : 0<τ)
    (hαI : (α.path 1).re∈Ioo l u) (hβI : (β.path 1).re∈Ioo l u)
    (hLow : ∀ z∈S h,z∈lowRect l u τ→P z∈D) :
    JoinedIn (Subtype.val ⁻¹' (Q⁻¹' D) : Set (S k))
      ⟨T (β.path t),Tm (β.interior t ht)⟩ ⟨coarse 1,hC⟩ := by
  have hOriginal := actual_original_hop_lift_eq B α coarse Td Tm Te hEq hv hPin
  let G := S k∩Q⁻¹' D
  have hG : IsOpen G := B.diff.continuousOn.isOpen_inter_preimage (isOpen_S k) hD
  have hG1 : coarse 1∈G := ⟨hC,hCD⟩
  obtain ⟨ε,hε,hεG⟩ := Metric.mem_nhds_iff.mp ((hG.preimage coarse.continuous).mem_nhds hG1)
  have hNear : ∀ᶠ s:ℝ in 𝓝[<] (1:ℝ),1-ε<s∧s<1 := Ioo_mem_nhdsLT (by linarith)
  obtain ⟨s,hs,hs',hαL⟩ := (hNear.and (actual_late_low_rectangle α hτ hαI)).exists
  let a : I := ⟨s,hs'.1.le,hs'.2.le⟩
  have ha : a∈Ioo (0:I) 1 := hs'
  have hGSeg (w : I) (hw : w∈Icc a 1) : coarse w∈G := by
    apply hεG
    change dist (w:ℝ) (1:ℝ)<ε
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr w.2.2)]
    have hw' : s≤(w:ℝ) := hw.1
    linarith [hw']
  have hAfter : ∀ᶠ s:ℝ in 𝓝[<] (1:ℝ),(t:ℝ)<s∧s<1 := Ioo_mem_nhdsLT ht.2
  obtain ⟨s',hs',hs'',hβL⟩ := (hAfter.and (actual_late_low_rectangle β hτ hβI)).exists
  let b : I := ⟨s',hs''.1.le,hs''.2.le⟩
  have hb : b∈Ioo (0:I) 1 := hs''
  have htb : t≤b := hs'.1.le
  let za : S h := ⟨α.path a,α.interior a ha⟩
  let zb : S h := ⟨β.path b,β.interior b hb⟩
  have hFirst := actual_join_curve_segment β.path htb
    (fun w hw=>β.interior w ⟨ht.1.trans_le hw.1,hw.2.trans_lt hb.2⟩)
    (fun w hw=>hβ w ⟨ht.1.trans_le hw.1,hw.2.trans_lt hb.2⟩)
  -- Convex low rectangle provides the exact original fine mark join.
  have hLowC : Convex ℝ (S h∩lowRect l u τ) :=
    (GeneralMultibrot.CanonicalStripAutomorphism.convex_S h).inter (lowRect_convex l u τ)
  have hPathC := hLowC.isPathConnected ⟨zb,zb.2,hβL⟩
  let W : Set (S h) := Subtype.val ⁻¹' lowRect l u τ
  have hW : IsPathConnected W := by
    have he : (Subtype.val : S h→ℂ) ⁻¹' (S h∩lowRect l u τ)=W := by
      ext w
      exact ⟨fun hw=>hw.2,fun hw=>⟨w.2,hw⟩⟩
    exact he ▸ hPathC.preimage_coe inter_subset_left
  have hJoin : JoinedIn (Subtype.val ⁻¹' (P⁻¹' D) : Set (S h)) zb za :=
    (hW.joinedIn zb hβL za hαL).mono (fun w hw=>hLow w w.2 hw)
  have hJoined := actual_lift_joined_pair Td Tm Te (hFirst.trans hJoin)
  have hJoinC := actual_join_curve_segment coarse (show a≤(1:I) from a.2.2)
    (fun w hw=>(hGSeg w hw).1) (fun w hw=>(hGSeg w hw).2)
  have he : (⟨T za,Tm za.2⟩:S k)=⟨coarse a,(hGSeg a ⟨le_rfl,a.2.2⟩).1⟩ :=
    Subtype.ext (hOriginal a ha)
  rw [he] at hJoined
  exact hJoined.trans hJoinC

end GeneralMultibrot.CanonicalFullContinuum
