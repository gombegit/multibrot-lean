/- From the literal actual intrinsic path choose its true finite
upper ideal coordinate, and transport an actual H1 proper reference
to the same canonical rectangle orientation (or its literal reverse).
The same physical parametrization is retained, with exact deck
translations. No reversed class membership or second H1 choice.
Source pending fresh revalidation. -/
module
public import GeneralMultibrot.ActualALIntrinsicWideWholeDispatch
public import GeneralMultibrot.ActualALReferenceExactClass
public import GeneralMultibrot.CanonicalActualReverseProperEnd
public import GeneralMultibrot.CanonicalActualIntrinsicPathImage

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.CanonicalActualALClassType
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2400000

theorem actual_AL_intrinsic_literal_finite_upper
    {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){b:ℕ}(l u:ι→Fin b→ℝ)
    (q:Quotient (actualSideSetoid P h b))(γ:C(I,ℂ))
    (hRep:actualIntrinsicPathRep l u (Sum.inl q) γ):
    ∃D:SideDatum P h b,Quotient.mk (actualSideSetoid P h b) D=q∧
      ∃α:ProperIdealPath (h D.arc.e) 0 (h D.arc.e) univ D.arc.J,
        (α.path 0).re∈Ioo (l D.arc.e D.left+D.lx) (u D.arc.e D.left+D.lx)∧
        (∀t∈Ioo (0:I) 1,P D.arc.e (α.path t)=γ t)∧
        ∃y∈Ioo (l D.arc.f D.right+D.rx) (u D.arc.f D.right+D.rx),
          Tendsto D.arc.T (𝓝[S (h D.arc.e)] (α.path 1)) (𝓝[S (h D.arc.f)] (y:ℂ)):=by
  obtain ⟨D,hq,α,h0,hProj,y,hy,hyL⟩:=hRep
  obtain ⟨r,_,_,hrM,hrL⟩:=actual_far_boundary H D.arc
  have he:α.path 1=(r y:ℂ)+h D.arc.e*Complex.I:=actual_proper_far_coordinate_eq hrL α hyL
  have hJ:(α.path 1).re∈D.arc.J:=by
    rw [he];simpa using hrM (mem_univ y)
  let β:ProperIdealPath (h D.arc.e) 0 (h D.arc.e) univ D.arc.J:=
    ⟨α.path,α.interior,α.start,hJ,α.finish.2⟩
  exact ⟨D,hq,β,h0,hProj,y,hy,hyL⟩

theorem actual_AL_reverse_proper_reference_exact
    {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(a:Arc P h)
    (ζ:ProperIdealPath (h a.e) 0 (h a.e) univ a.J):
    ∃η:ProperIdealPath (h a.f) 0 (h a.f) univ (a.rev H.pos).J,
      ∀t∈Ioo (0:I) 1,P a.f (η.path t)=P a.e (ζ.path (unitInterval.symm t)):=by
  obtain ⟨v,hv,hNear⟩:=a.low H (ζ.path 0).re
  obtain ⟨x,hFar⟩:=a.up H ζ.finish.1
  have hTop:ζ.path 1=((ζ.path 1).re:ℂ)+h a.e*Complex.I:=by apply Complex.ext <;> simp [ζ.finish.2]
  rw [←hTop] at hFar
  have hN:Tendsto (a.T∘(actualProperPath ζ).extend) (𝓝[>] (0:ℝ))
      (𝓝[S (h a.f)] ((v:ℂ)+h a.f*Complex.I)):=
    hNear.comp (actual_proper_lower_start_limit ζ)
  have hF:Tendsto (a.T∘(actualProperPath ζ).extend) (𝓝[<] (1:ℝ)) (𝓝[S (h a.f)] (x:ℂ)):=
    hFar.comp (actual_AL_terminal_strip_limit ζ)
  obtain ⟨η,hη0,hη1,hη,hProj⟩:=actual_reverse_proper_end a.L ζ
    (z:=(v:ℂ)+h a.f*Complex.I) (f:=h a.f) (by simp) hN hF
  have hv':(η.path 1).re∈(a.rev H.pos).J:=by rw [hη1];simpa using hv
  let β:ProperIdealPath (h a.f) 0 (h a.f) univ (a.rev H.pos).J:=
    ⟨η.path,η.interior,η.start,hv',η.finish.2⟩
  exact ⟨β,hProj⟩

/-- Literal choice of the orientation of the original path.
The exact canonical lower and far sides always use the same
chosen original canonical arc b. -/
def actualALOrientTime (rev:Bool)(t:I):I:=if rev then unitInterval.symm t else t

theorem actual_AL_orient_time_interior (rev:Bool){t:I}(ht:t∈Ioo (0:I) 1):
    actualALOrientTime rev t∈Ioo (0:I) 1:=by
  cases rev
  · exact ht
  · change 0<1-(t:ℝ)∧1-(t:ℝ)<1
    exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩

theorem actual_AL_reference_to_canonical_orientation
    {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){a b:Arc P h}(hRel:a.Rel H.pos b):
    ∃rev:Bool,∀ζ:ProperIdealPath (h a.e) 0 (h a.e) univ a.J,
      ∃η:ProperIdealPath (h b.e) 0 (h b.e) univ b.J,
        ∀t∈Ioo (0:I) 1,P b.e (η.path t)=P a.e (ζ.path (actualALOrientTime rev t)):=by
  rcases hRel with hRel|hRel
  · refine ⟨false,?_⟩
    intro ζ
    obtain ⟨he,hf,n,m,hArc⟩:=hRel
    obtain ⟨η,_,hProj⟩:=actual_AL_exact_oriented_reference_rebase H he hf n m hArc ζ
    exact ⟨η,hProj⟩
  · refine ⟨true,?_⟩
    intro ζ
    obtain ⟨η,hη⟩:=actual_AL_reverse_proper_reference_exact H a ζ
    have hE:(a.rev H.pos).Eqv b:=by simpa using hRel.rev H.pos
    obtain ⟨he,hf,n,m,hArc⟩:=hE
    obtain ⟨η',_,hProj⟩:=actual_AL_exact_oriented_reference_rebase H he hf n m hArc η
    refine ⟨η',fun t ht=>?_⟩
    exact (hProj t ht).trans (hη t ht)

end GeneralMultibrot.ActualALMeasuredSelection
