/- Actual H4 terminal same old physical line. The initial old
prefix and the selected new local access are calibrated to the
literal original coarse and fine proper lifts, through the exact
common inclusion square. At the terminal interior point their
old lifts therefore coincide; one-hole deck fibers remove every
possible untracked integer. -/
module
public import GeneralMultibrot.ActualDLH4LocalInclusionAlignment
public import GeneralMultibrot.ActualDLH4ReferenceInclusion
public import GeneralMultibrot.ActualDLNestedCompletedContact

@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 2600000
local notation "Ipar" => Ioo (0:ℝ) 1

/-- Equal physical open paths with the same exact finite real
lower limit determine the SAME universal lift. The actual low
injectivity collar and continuation suffice for multi-hole AF. -/
theorem actual_H4_equal_lifts_same_lower {Y:Set ℂ}{N:Filter ℂ}{P:ℂ→ℂ}{h:ℝ}
    (A:AF Y N P h){g j:ℝ→ℂ}(gc:ContinuousOn g Ipar)(jc:ContinuousOn j Ipar)
    (gm:MapsTo g Ipar (S h))(jm:MapsTo j Ipar (S h))(hPhys:∀t∈Ipar,P (g t)=P (j t))
    {x:ℝ}(gL:Tendsto g (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)))(jL:Tendsto j (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ))):
    ∀t∈Ipar,g t=j t:=by
  obtain ⟨ε,hε,hInj⟩:=A.inj
  have hG:∀ᶠ t:ℝ in 𝓝[>] 0,(g t).im<ε:=
    (continuous_im.tendsto _ |>.comp gL).eventually (gt_mem_nhds (show (x:ℂ).im<ε by simpa using hε))
  have hJ:∀ᶠ t:ℝ in 𝓝[>] 0,(j t).im<ε:=
    (continuous_im.tendsto _ |>.comp jL).eventually (gt_mem_nhds (show (x:ℂ).im<ε by simpa using hε))
  have hDiff:∀ᶠ t:ℝ in 𝓝[>] 0,|(j t-g t).re|<1:=by
    have ht:= (continuous_abs.comp continuous_re).continuousAt.tendsto.comp (jL.sub gL)
    exact ht.eventually (gt_mem_nhds (by simp))
  obtain ⟨t,ht,hg,hj,hd⟩:=((show ∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ipar from Ioo_mem_nhdsGT one_pos).and (hG.and (hJ.and hDiff))).exists
  obtain ⟨n,hn⟩:=hInj _ (gm ht) _ (jm ht) hg hj (hPhys _ ht)
  have he:(j t-g t).re=(n:ℝ):=by rw [hn,add_sub_cancel_left];simp
  rw [he,abs_lt] at hd
  have hneg:(-1:ℤ)<n:=by exact_mod_cast hd.1
  have hpos:n<1:=by exact_mod_cast hd.2
  have hn0:n=0:=by omega
  have h0:g t=j t:=by simpa [hn0] using hn.symm
  exact A.uniq isPreconnected_Ioo gc jc gm hPhys ht h0

/-- Exact old global lift at the actual full-prefix endpoint.
The initial mark is the already calibrated real mark of the
literal original canonical leaf. -/
theorem actual_H4_old_prefix_endpoint_mark {U K Y:Set ℂ}{N:Filter ℂ}
    (A:RingCoordinates U K){Q f:ℂ→ℂ}{k:ℝ}(H:AF Y N Q k)
    (E:EndTransport A.P Q f A.h k)
    {g χ:ℝ→ℂ}(gc:Continuous g)(gm:MapsTo g Ipar (S A.h))
    (χc:ContinuousOn χ Ipar)(χm:MapsTo χ Ipar (S k))
    {s v u:ℝ}(hs:s∈Ipar)(h0:g 0=(v:ℂ))(hMark:E.k v=u)
    (χL:Tendsto χ (𝓝[>] (0:ℝ)) (𝓝 (u:ℂ)))
    (h1:g 1∈S A.h)(hPhys:∀t∈Ipar,Q (E.T (g t))=Q (χ (s*t))):
    E.T (g 1)=χ s:=by
  let r:ℝ→ℝ:=fun t=>s*t
  have rc:Continuous r:=continuous_const.mul continuous_id
  have rm:MapsTo r Ipar Ipar:=fun t ht=>⟨mul_pos hs.1 ht.1,(mul_lt_mul_of_pos_left ht.2 hs.1).trans_le (by simpa using hs.2.le)⟩
  have gL:Tendsto g (𝓝[>] (0:ℝ)) (𝓝[S A.h] (v:ℂ)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,(show ∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ipar from Ioo_mem_nhdsGT one_pos).mono gm⟩
    rw [←h0]
    exact gc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hGL:Tendsto (E.T∘g) (𝓝[>] (0:ℝ)) (𝓝 (u:ℂ)):=hMark ▸ (E.low v).comp gL
  have hJL:Tendsto (χ∘r) (𝓝[>] (0:ℝ)) (𝓝 (u:ℂ)):=χL.comp (actual_positive_scale_lower_nhds hs.1)
  have hEq:=actual_H4_equal_lifts_same_lower H (E.d.continuousOn.comp gc.continuousOn gm)
    (χc.comp rc.continuousOn rm) (E.m.comp gm) (χm.comp rm) hPhys hGL hJL
  have hG1:Tendsto (E.T∘g) (𝓝[<] (1:ℝ)) (𝓝 (E.T (g 1))):=
    (E.d.continuousOn.continuousAt ((isOpen_S _).mem_nhds h1)).tendsto.comp
      ((gc.continuousAt (x:=(1:ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
  have hr1:Tendsto r (𝓝[<] (1:ℝ)) (𝓝 s):=by
    simpa [r] using (rc.continuousAt (x:=(1:ℝ))).tendsto.mono_left (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
  have hJ1:Tendsto (χ∘r) (𝓝[<] (1:ℝ)) (𝓝 (χ s)):=
    (χc.continuousAt (isOpen_Ioo.mem_nhds hs)).tendsto.comp hr1
  exact tendsto_nhds_unique (hG1.congr' ((show ∀ᶠ t:ℝ in 𝓝[<] 1,t∈Ipar from Ioo_mem_nhdsLT one_pos).mono hEq)) hJ1

/-- A local new-end access, calibrated to the SAME proper fine
middle, has exactly that global fine lift during its literal
positive initial subinterval. -/
theorem actual_H4_new_access_global_lift {U T Y:Set ℂ}{N:Filter ℂ}
    (B:RingCoordinates U T){P f:ℂ→ℂ}{h e:ℝ}(H:AF Y N P h)
    (E:EndTransport B.P P f B.h h){I₀ J₀:Set ℝ}(β:ProperIdealPath h 0 e I₀ J₀)
    {γ:ℝ→ℂ}(γc:ContinuousOn γ Ipar)(γm:MapsTo γ Ipar (S B.h))
    {x:ℝ}(γL:Tendsto γ (𝓝[>] (0:ℝ)) (𝓝[S B.h] (x:ℂ)))
    (hMark:E.k x=(β.path 0).re)
    {r:ℝ→ℝ}(rc:ContinuousOn r Ipar)(rm:MapsTo r Ipar Ipar)
    (r0:Tendsto r (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)))
    (hPhys:∀t∈Ipar,f (B.P (γ t))=P ((actualProperPath β).extend (r t))):
    ∀t∈Ipar,E.T (γ t)=(actualProperPath β).extend (r t):=by
  let ζ:ℝ→ℂ:=(actualProperPath β).extend
  have ζm:MapsTo ζ Ipar (S h):=by
    intro t ht;change (actualProperPath β).extend t∈S h
    rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩];exact β.interior _ ht
  have hGL:Tendsto (E.T∘γ) (𝓝[>] (0:ℝ)) (𝓝 ((β.path 0).re:ℂ)):=hMark ▸ (E.low x).comp γL
  have hJL:Tendsto (ζ∘r) (𝓝[>] (0:ℝ)) (𝓝 ((β.path 0).re:ℂ)):=
    ((actual_proper_lower_start_limit β).mono_right nhdsWithin_le_nhds).comp r0
  exact actual_H4_equal_lifts_same_lower H (E.d.continuousOn.comp γc γm)
    ((actualProperPath β).continuous_extend.continuousOn.comp rc rm) (E.m.comp γm) (ζm.comp rm)
    (fun t ht=>(E.c _ (γm ht)).trans (hPhys _ ht)) hGL hJL

/-- The selected completed H4 new access has the SAME old-lift
terminal point as the original full prefix, not a translated
representative. Uses the checked local/global inclusion square
and old genuine one-hole cyclic fibers. -/
theorem actual_H4_terminal_same_old_line {U K T Y:Set ℂ}{N:Filter ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(A:RingCoordinates U K)(B:RingCoordinates U T)
    {P Q f:ℂ→ℂ}{h k:ℝ}(E₀:EndTransport A.P Q f A.h k)(E₁:EndTransport B.P P f B.h h)
    {J L:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S B.h))(Jm:MapsTo J (S B.h) (S A.h))
    (Je:∀z∈S B.h,A.P (J z)=B.P z)
    (hSq:∀z∈S B.h,L (E₁.T z)=E₀.T (J z))
    {s t:ℝ}(hs:s∈Ipar)(hst:s<t)(ht:t≤1)
    {χ:ℝ→ℂ}(χc:ContinuousOn χ Ipar)
    {g₁:ℂ}(hg₁:g₁∈S A.h)(hOld:E₀.T g₁=χ s)
    {γ:ℝ→ℂ}(γc:ContinuousOn γ Ipar)(γm:MapsTo γ Ipar (S B.h))
    {p q:ℂ}(Γ:Path p q)(hp:A.P g₁=p)(hΓ:∀u∈Ipar,B.P (γ u)=Γ.extend u)
    {r:ℝ→ℝ}(rc:ContinuousOn r Ipar)(rm:MapsTo r Ipar Ipar)
    (r0:Tendsto r (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)))
    {I₀ J₀:Set ℝ}{e:ℝ}(β:ProperIdealPath h 0 e I₀ J₀)
    (hNew:∀u∈Ipar,E₁.T (γ u)=(actualProperPath β).extend (r u))
    (hMiddle:∀u∈Ipar,L ((actualProperPath β).extend u)=χ (s+u*(t-s))):
    Tendsto (J∘γ) (𝓝[>] (0:ℝ)) (𝓝 g₁):=by
  let ξ:=J∘γ
  have ξc:ContinuousOn ξ Ipar:=Jd.continuousOn.comp γc γm
  have ξm:MapsTo ξ Ipar (S A.h):=Jm.comp γm
  have ξP:∀u∈Ipar,A.P (ξ u)=Γ.extend u:=fun u hu=>(Je _ (γm hu)).trans (hΓ _ hu)
  have hΓL:Tendsto Γ.extend (𝓝[>] (0:ℝ)) (𝓝 p):=by
    simpa using (Γ.continuous_extend.continuousAt (x:=(0:ℝ))).tendsto.mono_left
      (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  have hpU:p∈U\K:=hp ▸ A.chart.af.maps hg₁
  obtain ⟨w,hw,hwp,hwL⟩:=actual_AF_interior_start_limit (hU.sdiff hK.isClosed) A.chart.af
    Γ.continuous_extend.continuousOn ξc ξm ξP hpU hΓL
  have hEL:Tendsto (E₀.T∘ξ) (𝓝[>] (0:ℝ)) (𝓝 (E₀.T w)):=
    (E₀.d.continuousOn.continuousAt ((isOpen_S _).mem_nhds hw)).tendsto.comp hwL
  have hEq:∀u∈Ipar,E₀.T (ξ u)=χ (s+r u*(t-s)):=by
    intro u hu
    change E₀.T (J (γ u))=χ (s+r u*(t-s))
    rw [←hSq _ (γm hu),hNew _ hu,hMiddle _ (rm hu)]
  have hParam:Tendsto (fun u:ℝ=>s+r u*(t-s)) (𝓝[>] (0:ℝ)) (𝓝 s):=by
    simpa using (((r0.mono_right nhdsWithin_le_nhds).mul_const (t-s)).const_add s)
  have hχL:Tendsto (fun u:ℝ=>χ (s+r u*(t-s))) (𝓝[>] (0:ℝ)) (𝓝 (χ s)):=
    (χc.continuousAt (isOpen_Ioo.mem_nhds hs)).tendsto.comp hParam
  have he:E₀.T w=E₀.T g₁:=by
    rw [hOld]
    exact tendsto_nhds_unique (hEL.congr' ((show ∀ᶠ u:ℝ in 𝓝[>] 0,u∈Ipar from Ioo_mem_nhdsGT one_pos).mono hEq)) hχL
  obtain ⟨n,hn⟩:=A.fibers g₁ hg₁ w hw (hp.trans hwp.symm)
  have h0:E₀.T g₁+n=E₀.T g₁:=by
    rw [←actual_H4_complex_deck_one E₀.per _ hg₁ n,←hn]
    exact he
  have hn0c:(n:ℂ)=0:=add_left_cancel (h0.trans (add_zero _).symm)
  have hn0:n=0:=by exact_mod_cast hn0c
  have hwg:w=g₁:=by simpa [hn0] using hn
  exact hwg ▸ hwL

end GeneralMultibrot.ActualDLRealAttachment
