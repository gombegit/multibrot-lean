/- Same marked old reference from two complete beta halves, with
the genuine proper-path middle at 1/2 rather than artificial quarter
segments. Both projected comparison paths are lifted directly in the
common old physical annulus. -/
module
public import GeneralMultibrot.ActualDLReferenceCommonRingLineRaw
public import GeneralMultibrot.ActualDLReferenceNearParam
@[expose] public section
open Set Filter Topology Function Complex unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment

def H4half (t:I):I:=⟨(t:ℝ)/2,div_nonneg t.2.1 (by norm_num),by linarith [t.2.2]⟩

theorem H4half_cont:Continuous H4half:=
  (continuous_subtype_val.div_const _).subtype_mk _

theorem H4half_inner(t:I)(ht:0<t):H4half t∈Ioo (0:I) 1:=by
  change 0<(t:ℝ)/2∧(t:ℝ)/2<1
  constructor <;> linarith [show 0<(t:ℝ) from ht,t.2.2]

theorem actual_H4_half_tendsto:
    Tendsto (fun t:ℝ=>(H4half (Set.projIcc 0 1 zero_le_one t):ℝ))
      (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
  apply (actual_positive_scale_lower_nhds (show (0:ℝ)<1/2 by norm_num)).congr'
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  rw [projIcc_of_mem _ (show t∈Icc (0:ℝ) 1 from ⟨ht.1.le,ht.2.le⟩)]
  change (1/2:ℝ)*t=t/2
  ring

theorem actual_H4_projected_whole_half_old_line {ι κ:Type*}
    {X Y U K T V B:Set ℂ}{N:ι→Filter ℂ}{M:κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HT:Sys Y M Q k)(a:Arc P h)(b:Arc Q k)
    {J pi₀ pi₁ rho:ℂ→ℂ}(Jd:DifferentiableOn ℂ J (S (h a.e)))
    (Jm:MapsTo J (S (h a.e)) (S (k b.e)))
    (Je:∀z∈S (h a.e),pi₀ (Q b.e (J z))=pi₁ (P a.e z))
    (hU:IsOpen U)(hK:IsCompact K)
    (A:RingCoordinates U K)(R:ReflectedOrdinaryEnd A.theta A.P A.h)
    (Ao:RingCoordinates V B)(Es:EndTransport A.P Ao.P rho A.h Ao.h)
    (Eg:EndTransport (Q b.e) Ao.P pi₀ (k b.e) Ao.h)
    (B₀:PhysicalAttachment T K (U\K)){p α:ℂ}(hp:p∈B₀.B∩(T\K))
    (Γ:Path B₀.p α)(Λ:Path p α)
    (hΓ:∀t:I,0<t→Γ t∈B₀.B)(hΛ:∀t:I,Λ t∈B₀.B)
    (ζ:ProperIdealPath (k b.e) 0 (k b.e) univ b.J)
    (π:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    (hNear₀:∀t:I,0<t→pi₁ (P a.e (π.path (H4half t)))=rho (Λ t))
    (hNear₁:∀t:I,0<t→pi₀ (Q b.e (ζ.path (H4half t)))=rho (Γ t))
    (hPin:J (π.path (H4half 1))=ζ.path (H4half 1)):
    ∃x:ℝ,∃w:ℂ,Es.k x=Eg.k (ζ.path 0).re∧
      MixedContactLabel (T:=T) A R x w∧A.P w=p∧w∈S A.h∧
      Tendsto (fun t:ℝ=>Eg.T (J (π.path (H4half (Set.projIcc 0 1 zero_le_one t)))))
        (𝓝[>] (0:ℝ)) (𝓝 (Es.T w)):=by
  let g:I→ℂ:=fun t=>Eg.T (ζ.path (H4half t))
  let lp:I→ℂ:=fun t=>Eg.T (J (π.path (H4half t)))
  have gmc:MapsTo (fun t:I=>ζ.path (H4half t)) (Ioc (0:I) 1) (S (k b.e)):=
    fun t ht=>ζ.interior _ (H4half_inner t ht.1)
  have pmc:MapsTo (fun t:I=>π.path (H4half t)) (Ioc (0:I) 1) (S (h a.e)):=
    fun t ht=>π.interior _ (H4half_inner t ht.1)
  have gc:ContinuousOn g (Ioc (0:I) 1):=
    Eg.d.continuousOn.comp (ζ.path.continuous.comp H4half_cont).continuousOn gmc
  have lpc:ContinuousOn lp (Ioc (0:I) 1):=
    Eg.d.continuousOn.comp
      (Jd.continuousOn.comp (π.path.continuous.comp H4half_cont).continuousOn pmc) (Jm.comp pmc)
  have hg:∀t:I,0<t→ g t∈S Ao.h∧Ao.P (g t)=rho (Γ t):=by
    intro t ht
    have hm:=gmc (show t∈Ioc (0:I) 1 from ⟨ht,t.2.2⟩)
    exact ⟨Eg.m hm,(Eg.c _ hm).trans (hNear₁ t ht)⟩
  have hlp:∀t:I,0<t→lp t∈S Ao.h∧Ao.P (lp t)=rho (Λ t):=by
    intro t ht
    have hm:=pmc (show t∈Ioc (0:I) 1 from ⟨ht,t.2.2⟩)
    exact ⟨Eg.m (Jm hm),(Eg.c _ (Jm hm)).trans ((Je _ hm).trans (hNear₀ t ht))⟩
  have hgPin:g 1=lp 1:=by dsimp [g,lp];rw [hPin]
  obtain ⟨v,zc,zm,zlo,zhi⟩:=actual_H4_proper_marked_limits HT b ζ
  have hLim:Tendsto (fun t:ℝ=>ζ.path (H4half (Set.projIcc 0 1 zero_le_one t)))
      (𝓝[>] (0:ℝ)) (𝓝[S (k b.e)] ((ζ.path 0).re:ℂ)):=by
    apply (zlo.comp actual_H4_half_tendsto).congr
    intro t
    exact Path.extend_apply (actualProperPath ζ) (H4half (Set.projIcc 0 1 zero_le_one t)).2
  have hgL:Tendsto (fun t:ℝ=>g (Set.projIcc 0 1 zero_le_one t)) (𝓝[>] (0:ℝ))
      (𝓝 (Eg.k (ζ.path 0).re:ℂ)):=(Eg.low _).comp hLim
  exact actual_H4_common_ring_exact_attachment_line_raw hU hK A R B₀ Ao Es hp Γ Λ hΓ hΛ
    gc hgL lpc hg hlp hgPin

end GeneralMultibrot.ActualDLRealAttachment
