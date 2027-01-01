/-
Private general-degree Multibrot AL5.2/6.2. Actual intrinsically
wide side class rectangles supply genuine WideMarkedSideClass
data in a common universal cover, including nontrivial arcs
and true same-flower peripheral classes. The two original
physical side labels, offsets and lift transition remain exact.
-/
module
public import GeneralMultibrot.CanonicalActualWideCommonHP
public import GeneralMultibrot.CanonicalPhysicalMarkedMonotonicity

@[expose] public section
open Set Filter Topology Complex Function
open scoped Real
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualWideCommonHP
noncomputable section
namespace GeneralMultibrot.CanonicalActualIntrinsicWideRealization
set_option maxHeartbeats 2300000

def identityEndLift (P:ℂ→ℂ)(h:ℝ):Lift P P h h id id:=
  ⟨differentiableOn_id,fun _ hz=>hz,differentiableOn_id,fun _ hz=>hz,
    fun _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl⟩

/-- The ordinary real mark in its own actual chart is its
positive HP exponential coordinate. -/
theorem actual_identity_end_HP_mark {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h)(e:ι):
    hpEndMark H (identityEndLift (P e) (h e))=lowerMark (h e):=by
  funext x
  apply hpEndMark_unique
  have hl:=((se_diff (h e)).continuous.continuousAt (x:=(x:ℂ))).tendsto.mono_left
    (show 𝓝[S (h e)] (x:ℂ)≤𝓝 (x:ℂ) from nhdsWithin_le_nhds)
  change Tendsto (se (h e)) _ (𝓝 (se (h e) (x:ℂ))) at hl
  have he:se (h e) (x:ℂ)=(lowerMark (h e) x:ℂ):=by unfold se lowerMark;push_cast;rfl
  rw [he] at hl
  exact hl

/-- Actual far-side mark in the initial arc's own chart is
the negative HP exponential of the true far transition. -/
theorem actual_far_end_HP_mark {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h)(a:Arc P h){r:ℝ→ℝ}
    (hr:∀x:ℝ,Tendsto a.T' (𝓝[S (h a.f)] (x:ℂ)) (𝓝[S (h a.e)] ((r x:ℂ)+h a.e*I))):
    hpEndMark H a.L.symm=farMark (h a.e) r:=by
  funext x
  apply hpEndMark_unique
  have e:=((se_diff (h a.e)).continuous.continuousAt.tendsto).comp ((hr x).mono_right nhdsWithin_le_nhds)
  change Tendsto (se (h a.e)∘a.T') _ (𝓝 (se (h a.e) ((r x:ℂ)+h a.e*I))) at e
  rw [show se (h a.e) ((r x:ℂ)+h a.e*I)=(farMark (h a.e) r x:ℂ) from exp_up (H.pos _) _] at e
  exact e

/-- Actual source arc with a genuine intrinsically wide marked
side rectangle supplies its concrete two lifted HP sides and
a genuine wide side realization in the source arc's own chart.
This records the exact physical transitions, both side labels
and original integer turns. -/
theorem actual_intrinsic_nontrivial_wide_realization {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h)(S₀:MarkedSidePartition ι)(a:Arc P h)
    (u:S₀.Side a.e)(v:S₀.Side a.f)(n k:ℤ)
    {r:ℝ→ℝ}(hr:∀x:ℝ,Tendsto a.T' (𝓝[S (h a.f)] (x:ℂ)) (𝓝[S (h a.e)] ((r x:ℂ)+h a.e*I)))
    {W:ℝ}{F G:ℂ→ℂ}(hW:1<W)
    (Q:MarkedHPRectangle W
      (lowerMark (h a.e) '' Ioo (S₀.lo a.e u+n) (S₀.hi a.e u+n))
      (farMark (h a.e) r '' Ioo (S₀.lo a.f v+k) (S₀.hi a.f v+k)) F G):
    ∃R:WideMarkedSideClass H S₀ a.e,R.W=W∧
      R.right=⟨a.e,u,n,id,id,identityEndLift (P a.e) (h a.e)⟩∧
      R.left=⟨a.f,v,k,a.T',a.T,a.L.symm⟩:=by
  let A:LiftedHPSide H S₀ a.e:=⟨a.e,u,n,id,id,identityEndLift (P a.e) (h a.e)⟩
  let B:LiftedHPSide H S₀ a.e:=⟨a.f,v,k,a.T',a.T,a.L.symm⟩
  have hA: A.ideal=lowerMark (h a.e) '' Ioo (S₀.lo a.e u+n) (S₀.hi a.e u+n):=by
    change hpEndMark H (identityEndLift (P a.e) (h a.e)) '' _ = _
    rw [actual_identity_end_HP_mark] <;> rfl
  have hB: B.ideal=farMark (h a.e) r '' Ioo (S₀.lo a.f v+k) (S₀.hi a.f v+k):=by
    change hpEndMark H a.L.symm '' _=_
    rw [actual_far_end_HP_mark H a hr] <;> rfl
  have hQ:MarkedHPRectangle W A.ideal B.ideal F G:=by rwa [hA,hB]
  have hAp:0<A.chosen:=by
    change 0<hpEndMark H (identityEndLift (P a.e) (h a.e)) A.mid
    rw [actual_identity_end_HP_mark]
    exact lowerMark_pos _ _
  have hBn:B.chosen<0:=by
    change hpEndMark H a.L.symm B.mid<0
    rw [actual_far_end_HP_mark H a hr]
    exact farMark_neg _ _ _
  exact ⟨⟨B,A,hBn.trans hAp,W,hW,F∘rt W,rt W∘G,hQ.reverse⟩,rfl,rfl,rfl⟩

/-- A genuine same-flower non-hop wide marked rectangle likewise
has the exact two chosen sides and actual integer offsets on
its real ordinary covering line. -/
theorem actual_intrinsic_peripheral_wide_realization {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h)(S₀:MarkedSidePartition ι)(e:ι)
    (u v:S₀.Side e)(n k:ℤ)
    (hsep:S₀.hi e u+n<S₀.lo e v+k∨S₀.hi e v+k<S₀.lo e u+n)
    {W:ℝ}{F G:ℂ→ℂ}(hW:1<W)
    (Q:MarkedHPRectangle W
      (lowerMark (h e) '' Ioo (S₀.lo e u+n) (S₀.hi e u+n))
      (lowerMark (h e) '' Ioo (S₀.lo e v+k) (S₀.hi e v+k)) F G):
    ∃R:WideMarkedSideClass H S₀ e,R.W=W∧
      ((R.left=⟨e,u,n,id,id,identityEndLift (P e) (h e)⟩∧R.right=⟨e,v,k,id,id,identityEndLift (P e) (h e)⟩)∨
       (R.right=⟨e,u,n,id,id,identityEndLift (P e) (h e)⟩∧R.left=⟨e,v,k,id,id,identityEndLift (P e) (h e)⟩)):=by
  let A:LiftedHPSide H S₀ e:=⟨e,u,n,id,id,identityEndLift (P e) (h e)⟩
  let B:LiftedHPSide H S₀ e:=⟨e,v,k,id,id,identityEndLift (P e) (h e)⟩
  have hA:A.ideal=lowerMark (h e) '' Ioo (S₀.lo e u+n) (S₀.hi e u+n):=by
    change hpEndMark H (identityEndLift (P e) (h e)) '' _=_
    rw [actual_identity_end_HP_mark] <;> rfl
  have hB:B.ideal=lowerMark (h e) '' Ioo (S₀.lo e v+k) (S₀.hi e v+k):=by
    change hpEndMark H (identityEndLift (P e) (h e)) '' _=_
    rw [actual_identity_end_HP_mark] <;> rfl
  have hQ:MarkedHPRectangle W A.ideal B.ideal F G:=by rwa [hA,hB]
  have hAc:A.chosen=lowerMark (h e) A.mid:=by change hpEndMark H (identityEndLift (P e) (h e)) A.mid=_;rw [actual_identity_end_HP_mark]
  have hBc:B.chosen=lowerMark (h e) B.mid:=by change hpEndMark H (identityEndLift (P e) (h e)) B.mid=_;rw [actual_identity_end_HP_mark]
  rcases hsep with h|h
  · have hAB:A.chosen<B.chosen:=by
      rw [hAc,hBc]
      exact lowerMark_mono (H.pos e) (A.mid_mem.2.trans (h.trans B.mid_mem.1))
    exact ⟨⟨A,B,hAB,W,hW,F,G,hQ⟩,rfl,Or.inl ⟨rfl,rfl⟩⟩
  · have hBA:B.chosen<A.chosen:=by
      rw [hAc,hBc]
      exact lowerMark_mono (H.pos e) (B.mid_mem.2.trans (h.trans A.mid_mem.1))
    exact ⟨⟨B,A,hBA,W,hW,F∘rt W,rt W∘G,hQ.reverse⟩,rfl,Or.inr ⟨rfl,rfl⟩⟩

end GeneralMultibrot.CanonicalActualIntrinsicWideRealization
