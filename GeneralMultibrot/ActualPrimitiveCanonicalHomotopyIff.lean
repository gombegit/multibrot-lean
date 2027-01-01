/- Exact forward direction for canonical proper classes. Near the
initial endpoint interpolate in its genuine universal chart; near
the terminal endpoint interpolate in the TERMINAL chart, transport
back, and blend only in the compact middle. Uniform physical
end avoidance proves properness. Combined with the checked converse,
this identifies actual marked proper homotopy classes with Arc.Eqv. -/
module
public import GeneralMultibrot.PrimitiveCanonicalLeafRealization
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveCanonicalProperClass GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.RouteArcCount
open GeneralMultibrot.PrimitiveProperHomotopyTails
namespace GeneralMultibrot.ActualPrimitiveCanonicalHomotopyIff
set_option maxHeartbeats 4000000

def mix (s:ℝ)(z w:ℂ):ℂ:=(1-s)•z+s•w
lemma mix_mem {h s:ℝ}{z w:ℂ}(hs: s∈Icc (0:ℝ) 1)(hz:z∈S h)(hw:w∈S h):
    mix s z w∈S h:=
  ((convex_Ioo 0 h).linear_preimage Complex.imCLM.toLinearMap) hz hw
    (sub_nonneg.2 hs.2) hs.1 (by ring)
@[simp] theorem mix_zero(z w:ℂ):mix 0 z w=z:=by simp [mix]
@[simp] theorem mix_one(z w:ℂ):mix 1 z w=w:=by simp [mix]
@[simp] theorem mix_same(s:ℝ)(z:ℂ):mix s z z=z:=by rw [mix,←add_smul];simp

/-- Two actual paths bearing the same marked canonical lift class have
a genuine proper homotopy in the original physical punctured surface. -/
theorem actual_same_arc_phom {ι:Type}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){a:Arc P h}(A B:MarkedPath (Y:=Y) a)
    (hCompact:∀C:Set Y,IsCompact C→∀ e,(Subtype.val '' C)ᶜ∈N e):
    PHom A.path B.path:=by
  let L:unitInterval×J→ℂ:=fun st=>mix st.1 (A.lift st.2) (B.lift st.2)
  let R:unitInterval×J→ℂ:=fun st=>mix st.1 (a.T (A.lift st.2)) (a.T (B.lift st.2))
  let v:J→ℝ:=fun t=>min 1 (max 0 (3*(t:ℝ)-1))
  have hv(t:J):v t∈Icc (0:ℝ) 1:=⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  have hvLo(t:J)(ht:(t:ℝ)<1/3):v t=0:=by
    dsimp [v];rw [max_eq_left (by linarith),min_eq_right zero_le_one]
  have hvHi(t:J)(ht:2/3<(t:ℝ)):v t=1:=by
    dsimp [v];rw [max_eq_right (by linarith),min_eq_left (by linarith)]
  have hLm(st:unitInterval×J):L st∈S (h a.e):=mix_mem st.1.2 (A.maps _) (B.maps _)
  have hRm(st:unitInterval×J):R st∈S (h a.f):=mix_mem st.1.2 (a.L.m (A.maps _)) (a.L.m (B.maps _))
  let G:unitInterval×J→ℂ:=fun st=>mix (v st.2) (L st) (a.T' (R st))
  have hGm(st:unitInterval×J):G st∈S (h a.e):=mix_mem (hv _) (hLm _) (a.L.m' (hRm _))
  have hLc:Continuous L:=by unfold L mix;fun_prop
  have hAc:Continuous (a.T∘A.lift):=a.L.d.continuousOn.comp_continuous A.lift.continuous A.maps
  have hBc:Continuous (a.T∘B.lift):=a.L.d.continuousOn.comp_continuous B.lift.continuous B.maps
  have hRc:Continuous R:=by
    change Continuous (fun st:unitInterval×J=>mix st.1 ((a.T∘A.lift) st.2) ((a.T∘B.lift) st.2))
    unfold mix
    have hReal:Continuous (fun st:unitInterval×J=>(st.1:ℝ)):=continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub hReal).smul (hAc.comp continuous_snd)).add (hReal.smul (hBc.comp continuous_snd))
  have hvc:Continuous v:=by unfold v;fun_prop
  have hTRc:Continuous (a.T'∘R):=a.L.d'.continuousOn.comp_continuous hRc hRm
  have hGc:Continuous G:=by
    change Continuous (fun st:unitInterval×J=>mix (v st.2) (L st) ((a.T'∘R) st))
    unfold mix;fun_prop
  let F:unitInterval×J→Y:=fun st=>⟨P a.e (G st),(H.af a.e).maps (hGm st)⟩
  have hFc:Continuous F:=((H.af a.e).diff.continuousOn.comp_continuous hGc hGm).subtype_mk _
  have h0(t:J):F (0,t)=A.path t:=by
    apply Subtype.ext
    change P a.e (mix (v t) (mix 0 (A.lift t) (B.lift t)) (a.T' (mix 0 (a.T (A.lift t)) (a.T (B.lift t)))))=(A.path t:ℂ)
    rw [mix_zero,mix_zero,a.L.l _ (A.maps t),mix_same,A.projects]
  have h1(t:J):F (1,t)=B.path t:=by
    apply Subtype.ext
    change P a.e (mix (v t) (mix 1 (A.lift t) (B.lift t)) (a.T' (mix 1 (a.T (A.lift t)) (a.T (B.lift t)))))=(B.path t:ℂ)
    rw [mix_one,mix_one,a.L.l _ (B.maps t),mix_same,B.projects]
  refine ⟨F,?_,h0,h1⟩
  refine isProperMap_iff_isCompact_preimage.2 ⟨hFc,fun C hC=>?_⟩
  let C₀:=Subtype.val '' C
  obtain ⟨ε,hε,hLow⟩:=(H.af a.e).low C₀ᶜ (hCompact C hC a.e)
  obtain ⟨ε',hε',hHigh⟩:=(H.af a.f).low C₀ᶜ (hCompact C hC a.f)
  obtain ⟨r₀,hr₀,hA₀⟩:=A.start ε hε
  obtain ⟨r₁,hr₁,hB₀⟩:=B.start ε hε
  obtain ⟨s₀,hs₀,hA₁⟩:=A.finish ε' hε'
  obtain ⟨s₁,hs₁,hB₁⟩:=B.finish ε' hε'
  let δ:=min (min r₀ r₁) (1/4)
  let δ':=min (min s₀ s₁) (1/4)
  have hδ:0<δ:=lt_min (lt_min hr₀ hr₁) (by norm_num)
  have hδ':0<δ':=lt_min (lt_min hs₀ hs₁) (by norm_num)
  let I₀:Set J:=Subtype.val ⁻¹' Icc δ (1-δ')
  have hI₀:IsCompact I₀:=by
    rw [Subtype.isCompact_iff,Subtype.image_preimage_coe]
    rw [inter_eq_right.2 (show Icc δ (1-δ')⊆J from fun t ht=>⟨hδ.trans_le ht.1,ht.2.trans_lt (by linarith)⟩)]
    exact isCompact_Icc
  have hBox:IsCompact ((univ:Set unitInterval)×ˢ I₀):=isCompact_univ.prod hI₀
  refine hBox.of_isClosed_subset (hC.isClosed.preimage hFc) ?_
  intro st hst
  have hstC:P a.e (G st)∈C₀:=⟨F st,hst,rfl⟩
  refine ⟨trivial,?_⟩
  constructor
  · by_contra! hn
    have h0lo:(st.2:ℝ)<1/3:=hn.trans (by dsimp [δ];linarith [min_le_right (min r₀ r₁) (1/4:ℝ)])
    have hAlo:A.lift st.2∈S ε:=⟨(A.maps _).1,hA₀ _ (hn.trans_le ((min_le_left _ _).trans (min_le_left _ _)))⟩
    have hBlo:B.lift st.2∈S ε:=⟨(B.maps _).1,hB₀ _ (hn.trans_le ((min_le_left _ _).trans (min_le_right _ _)))⟩
    have hGlo:G st∈S ε:=by
      change mix (v st.2) (L st) (a.T' (R st))∈S ε
      rw [hvLo _ h0lo,mix_zero]
      exact mix_mem st.1.2 hAlo hBlo
    exact hLow _ (hGm st) hGlo.2 hstC
  · by_contra! hn
    have hVhi:2/3<(st.2:ℝ):=by
      have hBound:δ'≤1/4:=min_le_right _ _
      linarith
    have hAhi:a.T (A.lift st.2)∈S ε':=⟨(a.L.m (A.maps _)).1,hA₁ _ (by
      have hBound:δ'≤s₀:=(min_le_left _ _).trans (min_le_left _ _);linarith)⟩
    have hBhi:a.T (B.lift st.2)∈S ε':=⟨(a.L.m (B.maps _)).1,hB₁ _ (by
      have hBound:δ'≤s₁:=(min_le_left _ _).trans (min_le_right _ _);linarith)⟩
    have hTop:a.T (G st)∈S ε':=by
      change a.T (mix (v st.2) (L st) (a.T' (R st)))∈S ε'
      rw [hvHi _ hVhi,mix_one,a.L.r _ (hRm st)]
      exact mix_mem st.1.2 hAhi hBhi
    exact hHigh _ (a.L.m (hGm st)) hTop.2 ((a.L.c _ (hGm st)).symm ▸ hstC)

/-- Genuine equal canonical arc classes imply proper homotopy,
with exact integer turns absorbed in their actual universal charts. -/
theorem actual_eval_eqv_phom {ι:Type}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){a b:Arc P h}(A:MarkedPath (Y:=Y) a)(B:MarkedPath (Y:=Y) b)
    (hCompact:∀C:Set Y,IsCompact C→∀ e,(Subtype.val '' C)ᶜ∈N e)
    (he:a.Eqv b):PHom A.path B.path:=by
  obtain ⟨he,hf,n,m,hEq⟩:=he
  let l:C(J,ℂ):=⟨fun t=>B.lift t-(n:ℂ),B.lift.continuous.sub continuous_const⟩
  have hLm(t:J):l t∈S (h a.e):=by
    rw [he]
    change B.lift t-(n:ℂ)∈S (h b.e)
    exact ⟨by simpa using (B.maps t).1,by simpa using (B.maps t).2⟩
  have hN(t:J):l t+(n:ℂ)=B.lift t:=by dsimp [l];ring
  have hT(t:J):a.T (l t)+(m:ℂ)=b.T (B.lift t):=by
    have h:=hEq (l t) (hLm t)
    rw [hN] at h
    exact h.symm
  let B':MarkedPath (Y:=Y) a:=
    {path:=B.path
     lift:=l
     maps:=hLm
     projects:=fun t=>by
       rw [he,←B.projects t,←hN t]
       exact ((H.af b.e).per (he ▸ hLm t) n).symm
     start:=fun ε hε=>by
       obtain ⟨δ,hδ,hB⟩:=B.start ε hε
       exact ⟨δ,hδ,fun t ht=>by simpa [l] using hB t ht⟩
     finish:=fun ε hε=>by
       obtain ⟨δ,hδ,hB⟩:=B.finish ε hε
       refine ⟨δ,hδ,fun t ht=>?_⟩
       have him:=congrArg Complex.im (hT t)
       simpa using (show (a.T (l t)).im<ε by rw [show (a.T (l t)).im=(b.T (B.lift t)).im by simpa using him];exact hB t ht) }
  exact actual_same_arc_phom H A B' hCompact

end GeneralMultibrot.ActualPrimitiveCanonicalHomotopyIff
