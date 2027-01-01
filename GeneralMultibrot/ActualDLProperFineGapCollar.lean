/-
Private general-degree Multibrot H4′. Every genuine flower-trivial
proper lower-lower gap preserves the actual old lifted collar component.
The ends can be truncated using only physical continuity of the old
contact path and ideal-coordinate continuity in the fine strip.
-/
module
public import GeneralMultibrot.ActualDLTrivialFineGapCollar
public import GeneralMultibrot.CanonicalLowMarkedRectangle
public import GeneralMultibrot.CanonicalProperIdealSlides

@[expose] public section
open Set Filter Topology Complex Function Metric unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalFullContinuum (ProperIdealPath lowRect lowRect_convex)
noncomputable section
namespace GeneralMultibrot.ActualDLAttachedPrefixLabels
set_option maxHeartbeats 2000000

/-- Actual contact tails in the old open collar and actual fine
lower ends in the same low region can be truncated at genuinely
interior parameters. -/
theorem actual_compact_low_tail_parameters {X Y:Type*}
    [TopologicalSpace X][TopologicalSpace Y]
    {p:X→Y}(hp:Continuous p){O:Set Y}(hO:IsOpen O)
    {x y:X}(α:Path x y)(hx:p x∈O)(hy:p y∈O)
    {h:ℝ}{J K:Set ℝ}(β:ProperIdealPath h 0 0 J K)
    {ε:ℝ}(hε:0<ε):
    ∃ s t:I,s∈Ioo (0:I) 1∧t∈Ioo (0:I) 1∧s<t∧
      (β.path s).im<ε∧(β.path t).im<ε∧
      (∀ r∈Icc 0 s,p (α r)∈O)∧∀ r∈Icc t 1,p (α r)∈O:=by
  let W:Set I := (p∘α)⁻¹'O∩(Complex.im∘β.path)⁻¹'Iio ε
  have hW:IsOpen W:=(hO.preimage (hp.comp α.continuous)).inter
    (isOpen_Iio.preimage (continuous_im.comp β.path.continuous))
  have hW0:(0:I)∈W:=⟨by simpa using hx,by simpa [β.start.2] using hε⟩
  have hW1:(1:I)∈W:=⟨by simpa using hy,by simpa [β.finish.2] using hε⟩
  obtain ⟨a,ha,haW⟩:=Metric.mem_nhds_iff.mp (hW.mem_nhds hW0)
  obtain ⟨b,hb,hbW⟩:=Metric.mem_nhds_iff.mp (hW.mem_nhds hW1)
  let u:=min a (1/4:ℝ)/2
  let v:=min b (1/4:ℝ)/2
  have hu:0<u:=half_pos (lt_min ha (by norm_num))
  have hv:0<v:=half_pos (lt_min hb (by norm_num))
  have hua:u<a:=by dsimp [u];linarith [min_le_left a (1/4:ℝ)]
  have hvb:v<b:=by dsimp [v];linarith [min_le_left b (1/4:ℝ)]
  have hu4:u≤1/8:=by dsimp [u];linarith [min_le_right a (1/4:ℝ)]
  have hv4:v≤1/8:=by dsimp [v];linarith [min_le_right b (1/4:ℝ)]
  let s:I:=⟨u,hu.le,by linarith⟩
  let t:I:=⟨1-v,by linarith,by linarith⟩
  have hs:s∈Ioo (0:I) 1:=⟨hu,by change u<1;linarith⟩
  have ht:t∈Ioo (0:I) 1:=⟨by change 0<1-v;linarith,by change 1-v<1;linarith⟩
  have hst:s<t:=by change u<1-v;linarith
  have hsW : ∀r∈Icc (0:I) s,r∈W:=by
    intro r hr;apply haW
    rw [mem_ball]
    change dist (r:ℝ) (0:ℝ)<a
    rw [Real.dist_eq,sub_zero,abs_of_nonneg r.2.1]
    exact (show (r:ℝ)≤u from hr.2).trans_lt hua
  have htW : ∀r∈Icc t (1:I),r∈W:=by
    intro r hr;apply hbW
    rw [mem_ball]
    change dist (r:ℝ) (1:ℝ)<b
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr r.2.2)]
    have hr' : 1-v≤(r:ℝ):=hr.1
    linarith
  exact ⟨s,t,hs,ht,hst,(hsW s ⟨hs.1.le,le_rfl⟩).2,
    (htW t ⟨le_rfl,ht.2.le⟩).2,fun r hr=>(hsW r hr).1,fun r hr=>(htW r hr).1⟩

/-- A true compact flower-trivial excursion with both fine ideal ends
on its lower line stays on the same old attached-collar sheet. This
derives the gap property from the proper path itself. -/
theorem actual_proper_lower_gap_same_collar {X Y:Type*}
    [TopologicalSpace X][TopologicalSpace Y]
    {p:X→Y}(hp:IsCoveringMap p){O:Set Y}(hO:IsOpen O)
    {x y:X}(α:Path x y)(hx:p x∈O)(hy:p y∈O)
    {h:ℝ}{J K:Set ℝ}(β:ProperIdealPath h 0 0 J K)
    {P:ℂ→Y}(hP:ContinuousOn P (S h))
    (hRel:∀t∈Ioo (0:I) 1,p (α t)=P (β.path t))
    {ε:ℝ}(hε:0<ε)(hLow:∀z∈S h,z.im<ε→P z∈O):
    y∈connectedComponentIn (p⁻¹' O) x:=by
  obtain ⟨s,t,hs,ht,hst,hβs,hβt,hPre,hPost⟩:=
    actual_compact_low_tail_parameters hp.continuous hO α hx hy β hε
  let a:S h:=⟨β.path s,β.interior s hs⟩
  let b:S h:=⟨β.path t,β.interior t ht⟩
  haveI : ContractibleSpace (S h) :=
    (GeneralMultibrot.CanonicalStripAutomorphism.convex_S h).contractibleSpace ⟨a,a.2⟩
  let L:Set (S h):=Subtype.val⁻¹'{z:ℂ|z.im<ε}
  have hC:Convex ℝ (S h∩{z:ℂ|z.im<ε}):=
    (GeneralMultibrot.CanonicalStripAutomorphism.convex_S h).inter
      ((convex_Iio ε).linear_preimage Complex.imLm)
  have hLC:IsPathConnected (S h∩{z:ℂ|z.im<ε}):=
    hC.isPathConnected ⟨a,a.2,hβs⟩
  have hEq:(Subtype.val:S h→ℂ)⁻¹'(S h∩{z:ℂ|z.im<ε})=L:=by
    ext z;exact ⟨fun hz=>hz.2,fun hz=>⟨z.2,hz⟩⟩
  have hL:IsPathConnected L:=hEq ▸ hLC.preimage_coe inter_subset_left
  let βP:Path (β.path 0) (β.path 1):=⟨β.path,rfl,rfl⟩
  have hJ:∀r∈Icc s t,r∈Ioo (0:I) 1:=fun r hr=>⟨hs.1.trans_le hr.1,hr.2.trans_lt ht.2⟩
  have hMid:∀r:I,(βP.subpath s t) r∈S h:=
    Path.subpath_apply_mem (fun r hr=>β.interior r (hJ r hr))
      ⟨le_rfl,hst.le⟩ ⟨hst.le,le_rfl⟩
  let βmid:Path a b:=(βP.subpath s t).codRestrict hMid
  let Q:S h→Y:=fun z=>P z
  have hQ:Continuous Q:=continuousOn_iff_continuous_domRestrict.mp hP
  have hmidRel:∀r:I,p ((α.subpath s t) r)=Q (βmid r):=by
    intro r
    change p ((α.subpath s t) r)=P (↑(βmid r):ℂ)
    rw [show βmid=(βP.subpath s t).codRestrict hMid from rfl,Path.codRestrict_coe]
    simp only [Path.coe_subpath,Function.comp_apply]
    change p (α (Icc.convexComb s t r))=P (β.path (Icc.convexComb s t r))
    exact hRel _ (hJ _ ⟨Icc.le_convexComb hst.le r,Icc.convexComb_le hst.le r⟩)
  have he := actual_complete_trivial_fine_gap_same_collar hp hQ hL
    (fun z hz=>hLow z z.2 hz) (α.subpath 0 s) (α.subpath s t) (α.subpath t 1)
    (fun r=>Path.subpath_apply_mem (γ:=α) (V:=p⁻¹'O) hPre ⟨le_rfl,s.2.1⟩ ⟨s.2.1,le_rfl⟩ r)
    (fun r=>Path.subpath_apply_mem (γ:=α) (V:=p⁻¹'O) hPost ⟨le_rfl,t.2.2⟩ ⟨t.2.2,le_rfl⟩ r)
    βmid hβs hβt hmidRel
  simpa only [α.source,α.target] using he

end GeneralMultibrot.ActualDLAttachedPrefixLabels
