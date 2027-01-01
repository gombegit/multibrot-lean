/-
Private all-degree Multibrot AL6.3. A genuine biholomorphic
physical conjugation transports the whole canonical universal
end chart without changing its source strip, its integer deck,
or any selected proper ideal endpoints. The low end transport
is separately obtained from actual compact/outer filters.
-/
module
public import GeneralMultibrot.CanonicalIdealB
public import GeneralMultibrot.CanonicalProperIdealSlides

@[expose] public section
open Set Filter Topology Function unitInterval
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalFullContinuum (ProperIdealPath)
noncomputable section
namespace GeneralMultibrot.ActualBaseAFConjugation
set_option maxHeartbeats 1600000

/-- True conjugation of one canonical AF chart by a globally
biholomorphic physical map. The canonical strip itself stays
literally the same. Low target filter must be checked physically;
the rest of the chart, including holomorphic disk lifting, is
derived from the inverse. -/
theorem actual_biholomorphic_AF_push {X Y:Set ℂ}{N N':Filter ℂ}
    {P G R:ℂ→ℂ}{h:ℝ}(A:AF X N P h)(hX:IsOpen X)
    (hG:DifferentiableOn ℂ G X)(hGn:∀z∈X,deriv G z≠0)
    (hGm:MapsTo G X Y)(hR:DifferentiableOn ℂ R Y)(hRm:MapsTo R Y X)
    (hRG:∀x∈X,R (G x)=x)(hGR:∀y∈Y,G (R y)=y)
    (hEnd:∀O∈N',∃ε>0,∀z∈S h,z.im<ε→G (P z)∈O):
    AF Y N' (G∘P) h:=by
  have hGi:InjOn G X:=fun x hx y hy he=>by
    rw [←hRG x hx,←hRG y hy,he]
  refine ⟨A.h_pos,hG.comp A.diff A.maps,hGm.comp A.maps,?_,?_,?_,?_,hEnd,?_⟩
  · intro z hz
    have hd:=((hG.differentiableAt (hX.mem_nhds (A.maps hz))).hasDerivAt.comp z
      (A.diff.differentiableAt ((isOpen_S h).mem_nhds hz)).hasDerivAt)
    rw [hd.deriv]
    exact mul_ne_zero (hGn _ (A.maps hz)) (A.deriv_ne _ hz)
  · intro z hz
    change G (P (z+1))=G (P z)
    rw [A.period z hz]
  · intro y hy
    obtain ⟨z,hz,he⟩:=A.surj (R y) (hRm hy)
    exact ⟨z,hz,by change G (P z)=y;rw [he,hGR y hy]⟩
  · intro C hCo hCv f hf hfm y₀ hy₀ a ha hEq
    have hAnchor:P a=R (f y₀):=by
      change G (P a)=f y₀ at hEq
      rw [←hEq,hRG _ (A.maps ha)]
    obtain ⟨L,Ld,Lm,Le,La⟩:=A.lift C hCo hCv (R∘f)
      (hR.comp hf hfm) (hRm.comp hfm) y₀ hy₀ a ha hAnchor
    refine ⟨L,Ld,Lm,fun y hy=>?_,La⟩
    change G (P (L y))=f y
    rw [Le y hy,Function.comp_apply,hGR _ (hfm hy)]
  · obtain ⟨ε,hε,hI⟩:=A.inj
    exact ⟨ε,hε,fun z hz w hw hzε hwε he=>hI z hz w hw hzε hwε
      (hGi (A.maps hz) (A.maps hw) he)⟩

/-- The genuine source class and the physically projected class
have the same universal-strip representative, both endpoints
and the signed integer shifts. Conversely every projected arc
recovers the literal source arc by physical injectivity. -/
def actual_global_arc_equiv {ι:Type*}{X:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys X N P h){G:ℂ→ℂ}(hGi:InjOn G X):
    Arc P h≃Arc (fun i=>G∘P i) h where
  toFun a:=⟨a.e,a.f,a.T,a.T',⟨a.L.d,a.L.m,a.L.d',a.L.m',a.L.l,a.L.r,
    fun z hz=>congrArg G (a.L.c z hz)⟩,a.N⟩
  invFun b:=⟨b.e,b.f,b.T,b.T',⟨b.L.d,b.L.m,b.L.d',b.L.m',b.L.l,b.L.r,
    fun z hz=>hGi ((H.af b.f).maps (b.L.m hz)) ((H.af b.e).maps hz) (b.L.c z hz)⟩,b.N⟩
  left_inv a:=by cases a;rfl
  right_inv b:=by cases b;rfl

/-- Both orientations of the actual class, with full signed
integer deck equivalence, are preserved and reflected. -/
theorem actual_global_arc_equiv_class {ι:Type*}{X:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys X N P h){G:ℂ→ℂ}(hGi:InjOn G X)
    (a b:Arc P h):
    ((actual_global_arc_equiv H hGi) a).Eqv ((actual_global_arc_equiv H hGi) b)
      ↔a.Eqv b:=Iff.rfl

theorem actual_global_arc_equiv_reverse {ι:Type*}{X:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys X N P h){G:ℂ→ℂ}(hGi:InjOn G X)
    (a:Arc P h):
    (actual_global_arc_equiv H hGi) (a.rev H.pos)=
      ((actual_global_arc_equiv H hGi) a).rev H.pos:=by
  cases a;rfl

/-- Actual proper representatives project with precisely their
original ordinary real marks. The converse is true at depth
zero because the actual physical projection is injective. -/
theorem actual_global_proper_representative {X:Set ℂ}{N:Filter ℂ}
    {P G:ℂ→ℂ}{h e f:ℝ}(A:AF X N P h)(hGi:InjOn G X)
    {J K:Set ℝ}(α:ProperIdealPath h e f J K)
    {γ:I→ℂ}(hγ:∀t∈Ioo (0:I) 1,γ t∈X):
    (∀ t∈Ioo (0:I) 1,P (α.path t)=γ t)↔
      (∀ t∈Ioo (0:I) 1,G (P (α.path t))=G (γ t)):=by
  constructor
  · exact fun h t ht=>congrArg G (h t ht)
  · exact fun h t ht=>hGi (A.maps (α.interior t ht)) (hγ t ht) (h t ht)

end GeneralMultibrot.ActualBaseAFConjugation
