/- Propagate an original vertical lifted old host component across
all skipped lower-lower detours, allowing infinitely many gaps.
No physical inclusion of the entire skipped path in a host is claimed;
the detour's two lift ends determine the same connected component. -/
module
public import GeneralMultibrot.ActualDLH4ContactCollarPropagation
public import GeneralMultibrot.CanonicalActualUniqueGapPrefix
public import GeneralMultibrot.ActualB13ProperOpenIntermediateComponent
public import GeneralMultibrot.ActualDLH4CommonInclusion
public import GeneralMultibrot.ActualDLWholeCollarDeck
public import GeneralMultibrot.CanonicalActualALRealizationStep
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalActualUniqueGapPrefix
open GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualDLRealAttachment
local notation "Ipar"=>Ioo (0:ℝ) 1

/-- A single skipped actual lower-lower source proper gap preserves
the old lifted host component of the ORIGINAL vertical at its
endpoints. The actual intermediate path may cross another old host;
covering uniqueness retains its exact integer throughout. -/
theorem actual_H4_skipped_analytic_gap_contact_closure
    {Y W:Set ℂ}{N M:Filter ℂ}{P Q L:ℂ→ℂ}{h k:ℝ}
    (A:AF Y N P h)(B:AF W M Q k)
    (Lm:MapsTo L (S k) (S h))(Le:∀z∈S k,P (L z)=Q z)
    (Lp:∀z∈S k,∀n:ℤ,L (z+(n:ℂ))=L z+n)
    (hFib:∀z∈S k,∀w∈S k,Q z=Q w→∃n:ℤ,w=z+n)
    {X:Set ℂ}{Nf:Filter ℂ}{Pf J inc:ℂ→ℂ}{hf r:ℝ}
    (Af:AF X Nf Pf hf)(hr:r∈Ioo 0 hf)
    (Jc:ContinuousOn J (S hf))(Jm:MapsTo J (S hf) (S h))
    (Je:∀z∈S hf,P (J z)=inc (Pf z))
    (Jlow:∀z∈S r,J z∈L '' S k)
    (β:ProperIdealPath hf 0 0 univ univ)
    (j:C(I,ℂ))(jm:∀u∈Ioo (0:I) 1,j u∈S h)
    (hPhys:∀u∈Ioo (0:I) 1,P (j u)=inc (Pf (β.path u)))
    (hJ0:∀ᶠ u in 𝓝[>] (0:I),j u∈L '' S k):
    j 1∈closure (L '' S k):=by
  let g:I→ℂ:=J∘β.path
  have gm:MapsTo g (Ioo (0:I) 1) (S h):=Jm.comp β.interior
  have gc:ContinuousOn g (Ioo (0:I) 1):=Jc.comp β.path.continuous.continuousOn β.interior
  have hG0:∀ᶠ u in 𝓝[>] (0:I),g u∈L '' S k:=by
    have hIm:Tendsto (fun u:I=>(β.path u).im) (𝓝[>] (0:I)) (𝓝 (0:ℝ)):=by
      simpa [Function.comp_def, β.start.2] using
        (((continuous_im.comp β.path.continuous).tendsto (0:I)).mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsGT (show (0:I)<1 from zero_lt_one),
      hIm.eventually (gt_mem_nhds hr.1)] with u hu hu'
    exact Jlow _ ⟨(β.interior _ hu).1,hu'⟩
  have hG1:∀ᶠ u in 𝓝[<] (1:I),g u∈L '' S k:=by
    have hIm:Tendsto (fun u:I=>(β.path u).im) (𝓝[<] (1:I)) (𝓝 (0:ℝ)):=by
      simpa [Function.comp_def, β.finish.2] using
        (((continuous_im.comp β.path.continuous).tendsto (1:I)).mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsLT (show (0:I)<1 from zero_lt_one),
      hIm.eventually (gt_mem_nhds hr.1)] with u hu hu'
    exact Jlow _ ⟨(β.interior _ hu).1,hu'⟩
  have hEqP(u:I)(hu:u∈Ioo (0:I) 1):P (g u)=P (j u):=
    (Je _ (β.interior _ hu)).trans (hPhys u hu).symm
  letI : NeBot (𝓝[>] (0:I)) := nhdsGT_neBot_of_exists_gt ⟨1,zero_lt_one⟩
  letI : NeBot (𝓝[<] (1:I)) := nhdsLT_neBot_of_exists_lt ⟨0,zero_lt_one⟩
  obtain ⟨u,hu,hg,hj⟩:=((show ∀ᶠ r : I in 𝓝[>] 0, r ∈ Ioo (0:I) 1 from Ioo_mem_nhdsGT zero_lt_one).and (hG0.and hJ0)).exists
  obtain ⟨n,hn⟩:=actual_H4_same_lower_collar_deck A B Lm Le Lp hFib hg hj (hEqP _ hu)
  have he:∀u∈Ioo (0:I) 1,j u=g u+n:=A.uniq isPreconnected_Ioo
    j.continuous.continuousOn (gc.add (continuousOn_const (c := (n:ℂ)))) jm
    (fun t ht=>(hEqP _ ht).symm.trans (A.per (gm ht) n).symm) hu hn
  have hJ1:∀ᶠ u in 𝓝[<] (1:I),j u∈L '' S k:=by
    filter_upwards [Ioo_mem_nhdsLT (show (0:I)<1 from zero_lt_one),hG1] with t ht hG
    obtain ⟨w,hw,hwg⟩:=hG
    refine ⟨w+n,CanonicalIdeal.add_mem hw n,?_⟩
    rw [Lp _ hw n,hwg,he _ ht]
  exact mem_closure_of_tendsto
    ((j.continuous.tendsto (1:I)).mono_left nhdsWithin_le_nhds) hJ1

/-- The actual original vertical through its skipped prefix contacts
retains the correct whole old host collar. The witness hOther is
exactly ActualTimeUniqueGap.other specialized to the original
primary near island, using actual_unique_nontrivial_gap_prefix_suffix.
No bound on number of raw detours or claim of physical host
containment between contacts. -/
theorem actual_H4_original_vertical_analytic_prefix_collar
    {ι:Type*}{Y W:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (HT:Sys Y N P h){e:ι}
    {Q L:ℂ→ℂ}{k:ℝ}{M:Filter ℂ}(B:AF W M Q k)
    (hWo:IsOpen W)(hWY:W⊆Y)(Lc:ContinuousOn L (S k))(Lm:MapsTo L (S k) (S (h e)))
    (Le:∀z∈S k,P e (L z)=Q z)
    (Lp:∀z∈S k,∀n:ℤ,L (z+(n:ℂ))=L z+n)
    (hFib:∀z∈S k,∀w∈S k,Q z=Q w→∃n:ℤ,w=z+n)
    {X:Set ℂ}{Nf:Filter ℂ}{Pf J inc:ℂ→ℂ}{hf r:ℝ}
    (Af:AF X Nf Pf hf)(hr:r∈Ioo 0 hf)
    (Jc:ContinuousOn J (S hf))(Jm:MapsTo J (S hf) (S (h e)))
    (Je:∀z∈S hf,P e (J z)=inc (Pf z))(Jlow:∀z∈S r,J z∈L '' S k)
    {C:Set I}(hC:IsClosed C)(h0:(0:I)∈C)
    (χ:C(I,ℂ))(χm:∀v∈Ioo (0:I) 1,χ v∈S (h e))
    {s:I}(hs:0<s)(hs1:s<1)
    (hContact:∀v∈C∩Iic s,0<v→P e (χ v)∈W)
    (hStart:χ 0∈closure (L '' S k)){δ:I}(hδ:0<δ)
    (hLow:∀v∈Ioo (0:I) δ,χ v∈L '' S k)
    (hOther:∀st∈actualContactGaps C,st.2≤s→
      ∃β:ProperIdealPath hf 0 0 univ univ,
        ∀v∈Ioo (0:I) 1,P e ((literalGap χ st) v)=inc (Pf (β.path v))):
    ∀v∈C∩Iic s,0<v→χ v∈L '' S k:=by
  let D:=S (h e)∩(P e)⁻¹'W
  let U:=L '' S k
  have hDo:IsOpen D:=(HT.af e).diff.continuousOn.isOpen_inter_preimage (isOpen_S _) hWo
  let w:ℂ:=(k/2:ℝ)*Complex.I
  have hw:w∈S k:=by
    change 0<w.im∧w.im<k
    simpa [w] using And.intro (half_pos B.h_pos) (half_lt_self B.h_pos)
  have hComp:connectedComponentIn D (L w)=U:=GeneralMultibrot.ActualDLRoofDeckUniqueness.actual_whole_collar_component HT B hWo hWY Lc Lm Le w hw
  have hUo:IsOpen U:=hComp ▸ hDo.connectedComponentIn
  have hClosed:closure U∩D⊆U:=by
    intro z hz
    rw [←hComp] at hz ⊢
    exact actual_open_component_closure_inside hDo hz.1 hz.2
  have hDcontact(v:I)(hv:v∈C∩Iic s)(hv0:0<v):χ v∈D:=
    ⟨χm _ ⟨hv0,hv.2.trans_lt hs1⟩,hContact _ hv hv0⟩
  have hStep(st:I×I)(hst:st∈actualContactGaps (C∩Iic s))
      (hA:χ st.1∈closure U):χ st.2∈closure U:=by
    have hstC:st∈actualContactGaps C:=by
      refine ⟨hst.1.1,hst.2.1.1,hst.2.2.1,?_⟩
      intro v hv hV
      exact hst.2.2.2 v hv ⟨hV,hv.2.le.trans hst.2.1.2⟩
    obtain ⟨β,hβ⟩:=hOther st hstC hst.2.1.2
    let j:=literalGap χ st
    have hjm(v:I)(hv:v∈Ioo (0:I) 1):j v∈S (h e):=by
      have hPar:=actual_contact_affine_mem_open hst.2.2.1 hv
      exact χm _ ⟨st.1.2.1.trans_lt hPar.1,hPar.2.trans_le st.2.2.2⟩
    have hJ0:∀ᶠ v in 𝓝[>] (0:I),j v∈U:=by
      by_cases hzero:st.1=0
      · have hParLim:Tendsto (Icc.convexComb st.1 st.2) (𝓝[>] (0:I)) (𝓝 (0:I)):=by
          simpa [hzero] using
            ((Icc.continuous_convexComb st.1 st.2).tendsto (0:I)).mono_left nhdsWithin_le_nhds
        filter_upwards [Ioo_mem_nhdsGT (show (0:I)<1 from zero_lt_one),
          hParLim.eventually (gt_mem_nhds hδ)] with v hv hδ'
        have hp:=actual_contact_affine_mem_open hst.2.2.1 hv
        exact hLow _ ⟨hzero ▸ hp.1,hδ'⟩
      · have h1:0<st.1:=lt_of_le_of_ne st.1.2.1 (Ne.symm hzero)
        have hU:χ st.1∈U:=hClosed ⟨hA,hDcontact _ hst.1 h1⟩
        have hj0:j 0=χ st.1:=(actualContactSubpath χ st).source
        exact ((j.continuous.tendsto (0:I)).mono_left nhdsWithin_le_nhds).eventually
          (hUo.mem_nhds (hj0.symm ▸ hU))
    have hEnd:=actual_H4_skipped_analytic_gap_contact_closure (HT.af e) B Lm Le Lp hFib Af hr Jc Jm Je Jlow β j hjm hβ hJ0
    exact (actualContactSubpath χ st).target ▸ hEnd
  have hAll:=actual_H4_contact_component_prefix (hC.inter isClosed_Iic) ⟨h0,hs.le⟩ χ hDo hUo hClosed
    hDcontact hStart hδ hLow hStep
  exact fun v hv hv0=>hClosed ⟨hAll _ hv,hDcontact _ hv hv0⟩

theorem actual_H4_skipped_analytic_gap_contact_closure_backward
    {Y W:Set ℂ}{N M:Filter ℂ}{P Q L:ℂ→ℂ}{h k:ℝ}
    (A:AF Y N P h)(B:AF W M Q k)
    (Lm:MapsTo L (S k) (S h))(Le:∀z∈S k,P (L z)=Q z)
    (Lp:∀z∈S k,∀n:ℤ,L (z+(n:ℂ))=L z+n)
    (hFib:∀z∈S k,∀w∈S k,Q z=Q w→∃n:ℤ,w=z+n)
    {X:Set ℂ}{Nf:Filter ℂ}{Pf J inc:ℂ→ℂ}{hf r:ℝ}
    (Af:AF X Nf Pf hf)(hr:r∈Ioo 0 hf)
    (Jc:ContinuousOn J (S hf))(Jm:MapsTo J (S hf) (S h))
    (Je:∀z∈S hf,P (J z)=inc (Pf z))
    (Jlow:∀z∈S r,J z∈L '' S k)
    (β:ProperIdealPath hf 0 0 univ univ)
    (j:C(I,ℂ))(jm:∀u∈Ioo (0:I) 1,j u∈S h)
    (hPhys:∀u∈Ioo (0:I) 1,P (j u)=inc (Pf (β.path u)))
    (hJ0:∀ᶠ u in 𝓝[<] (1:I),j u∈L '' S k):
    j 0∈closure (L '' S k):=by
  let g:I→ℂ:=J∘β.path
  have gm:MapsTo g (Ioo (0:I) 1) (S h):=Jm.comp β.interior
  have gc:ContinuousOn g (Ioo (0:I) 1):=Jc.comp β.path.continuous.continuousOn β.interior
  have hG0:∀ᶠ u in 𝓝[>] (0:I),g u∈L '' S k:=by
    have hIm:Tendsto (fun u:I=>(β.path u).im) (𝓝[>] (0:I)) (𝓝 (0:ℝ)):=by
      simpa [Function.comp_def, β.start.2] using
        (((continuous_im.comp β.path.continuous).tendsto (0:I)).mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsGT (show (0:I)<1 from zero_lt_one),
      hIm.eventually (gt_mem_nhds hr.1)] with u hu hu'
    exact Jlow _ ⟨(β.interior _ hu).1,hu'⟩
  have hG1:∀ᶠ u in 𝓝[<] (1:I),g u∈L '' S k:=by
    have hIm:Tendsto (fun u:I=>(β.path u).im) (𝓝[<] (1:I)) (𝓝 (0:ℝ)):=by
      simpa [Function.comp_def, β.finish.2] using
        (((continuous_im.comp β.path.continuous).tendsto (1:I)).mono_left nhdsWithin_le_nhds)
    filter_upwards [Ioo_mem_nhdsLT (show (0:I)<1 from zero_lt_one),
      hIm.eventually (gt_mem_nhds hr.1)] with u hu hu'
    exact Jlow _ ⟨(β.interior _ hu).1,hu'⟩
  have hEqP(u:I)(hu:u∈Ioo (0:I) 1):P (g u)=P (j u):=
    (Je _ (β.interior _ hu)).trans (hPhys u hu).symm
  letI : NeBot (𝓝[>] (0:I)) := nhdsGT_neBot_of_exists_gt ⟨1,zero_lt_one⟩
  letI : NeBot (𝓝[<] (1:I)) := nhdsLT_neBot_of_exists_lt ⟨0,zero_lt_one⟩
  obtain ⟨u,hu,hg,hj⟩:=((show ∀ᶠ r : I in 𝓝[<] 1, r ∈ Ioo (0:I) 1 from Ioo_mem_nhdsLT zero_lt_one).and (hG1.and hJ0)).exists
  obtain ⟨n,hn⟩:=actual_H4_same_lower_collar_deck A B Lm Le Lp hFib hg hj (hEqP _ hu)
  have he:∀u∈Ioo (0:I) 1,j u=g u+n:=A.uniq isPreconnected_Ioo
    j.continuous.continuousOn (gc.add (continuousOn_const (c := (n:ℂ)))) jm
    (fun t ht=>(hEqP _ ht).symm.trans (A.per (gm ht) n).symm) hu hn
  have hJ1:∀ᶠ u in 𝓝[>] (0:I),j u∈L '' S k:=by
    filter_upwards [Ioo_mem_nhdsGT (show (0:I)<1 from zero_lt_one),hG0] with t ht hG
    obtain ⟨w,hw,hwg⟩:=hG
    refine ⟨w+n,CanonicalIdeal.add_mem hw n,?_⟩
    rw [Lp _ hw n,hwg,he _ ht]
  exact mem_closure_of_tendsto
    ((j.continuous.tendsto (0:I)).mono_left nhdsWithin_le_nhds) hJ1

theorem actual_H4_original_vertical_analytic_suffix_collar
    {ι:Type*}{Y W:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (HT:Sys Y N P h){e:ι}
    {Q L:ℂ→ℂ}{k:ℝ}{M:Filter ℂ}(B:AF W M Q k)
    (hWo:IsOpen W)(hWY:W⊆Y)(Lc:ContinuousOn L (S k))(Lm:MapsTo L (S k) (S (h e)))
    (Le:∀z∈S k,P e (L z)=Q z)
    (Lp:∀z∈S k,∀n:ℤ,L (z+(n:ℂ))=L z+n)
    (hFib:∀z∈S k,∀w∈S k,Q z=Q w→∃n:ℤ,w=z+n)
    {X:Set ℂ}{Nf:Filter ℂ}{Pf J inc:ℂ→ℂ}{hf r:ℝ}
    (Af:AF X Nf Pf hf)(hr:r∈Ioo 0 hf)
    (Jc:ContinuousOn J (S hf))(Jm:MapsTo J (S hf) (S (h e)))
    (Je:∀z∈S hf,P e (J z)=inc (Pf z))(Jlow:∀z∈S r,J z∈L '' S k)
    {C:Set I}(hC:IsClosed C)(h1:(1:I)∈C)
    (χ:C(I,ℂ))(χm:∀v∈Ioo (0:I) 1,χ v∈S (h e))
    {s:I}(hs:0<s)(hs1:s<1)
    (hContact:∀v∈C∩Ici s,v<1→P e (χ v)∈W)
    (hStart:χ 1∈closure (L '' S k)){δ:I}(hδ:δ<1)
    (hLow:∀v∈Ioo δ (1:I),χ v∈L '' S k)
    (hOther:∀st∈actualContactGaps C,s≤st.1→
      ∃β:ProperIdealPath hf 0 0 univ univ,
        ∀v∈Ioo (0:I) 1,P e ((literalGap χ st) v)=inc (Pf (β.path v))):
    ∀v∈C∩Ici s,v<1→χ v∈L '' S k:=by
  let D:=S (h e)∩(P e)⁻¹'W
  let U:=L '' S k
  have hDo:IsOpen D:=(HT.af e).diff.continuousOn.isOpen_inter_preimage (isOpen_S _) hWo
  let w:ℂ:=(k/2:ℝ)*Complex.I
  have hw:w∈S k:=by
    change 0<w.im∧w.im<k
    simpa [w] using And.intro (half_pos B.h_pos) (half_lt_self B.h_pos)
  have hComp:connectedComponentIn D (L w)=U:=GeneralMultibrot.ActualDLRoofDeckUniqueness.actual_whole_collar_component HT B hWo hWY Lc Lm Le w hw
  have hUo:IsOpen U:=hComp ▸ hDo.connectedComponentIn
  have hClosed:closure U∩D⊆U:=by
    intro z hz
    rw [←hComp] at hz ⊢
    exact actual_open_component_closure_inside hDo hz.1 hz.2
  have hDcontact(v:I)(hv:v∈C∩Ici s)(hv0:v<1):χ v∈D:=
    ⟨χm _ ⟨hs.trans_le hv.2,hv0⟩,hContact _ hv hv0⟩
  have hStep(st:I×I)(hst:st∈actualContactGaps (C∩Ici s))
      (hA:χ st.2∈closure U):χ st.1∈closure U:=by
    have hstC:st∈actualContactGaps C:=by
      refine ⟨hst.1.1,hst.2.1.1,hst.2.2.1,?_⟩
      intro v hv hV
      exact hst.2.2.2 v hv ⟨hV,hst.1.2.trans hv.1.le⟩
    obtain ⟨β,hβ⟩:=hOther st hstC hst.1.2
    let j:=literalGap χ st
    have hjm(v:I)(hv:v∈Ioo (0:I) 1):j v∈S (h e):=by
      have hPar:=actual_contact_affine_mem_open hst.2.2.1 hv
      exact χm _ ⟨st.1.2.1.trans_lt hPar.1,hPar.2.trans_le st.2.2.2⟩
    have hJ0:∀ᶠ v in 𝓝[<] (1:I),j v∈U:=by
      by_cases hone:st.2=1
      · have hParLim:Tendsto (Icc.convexComb st.1 st.2) (𝓝[<] (1:I)) (𝓝 (1:I)):=by
          simpa [hone] using
            ((Icc.continuous_convexComb st.1 st.2).tendsto (1:I)).mono_left nhdsWithin_le_nhds
        filter_upwards [Ioo_mem_nhdsLT (show (0:I)<1 from zero_lt_one),
          hParLim.eventually (lt_mem_nhds hδ)] with v hv hδ'
        have hp:=actual_contact_affine_mem_open hst.2.2.1 hv
        exact hLow _ ⟨hδ',hone ▸ hp.2⟩
      · have h1':st.2<1:=lt_of_le_of_ne st.2.2.2 hone
        have hU:χ st.2∈U:=hClosed ⟨hA,hDcontact _ hst.2.1 h1'⟩
        have hj1:j 1=χ st.2:=(actualContactSubpath χ st).target
        exact ((j.continuous.tendsto (1:I)).mono_left nhdsWithin_le_nhds).eventually
          (hUo.mem_nhds (hj1.symm ▸ hU))
    have hEnd:=actual_H4_skipped_analytic_gap_contact_closure_backward (HT.af e) B Lm Le Lp hFib Af hr Jc Jm Je Jlow β j hjm hβ hJ0
    exact (actualContactSubpath χ st).source ▸ hEnd
  have hAll:=actual_H4_contact_component_suffix (hC.inter isClosed_Ici) ⟨h1,hs1.le⟩ χ hDo hUo hClosed
    hDcontact hStart hδ hLow hStep
  exact fun v hv hv0=>hClosed ⟨hAll _ hv,hDcontact _ hv hv0⟩

end GeneralMultibrot.ActualDLRealAttachment
