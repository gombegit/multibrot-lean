/-
Private general-degree Multibrot AL3.0. A genuine completed
physical path homotopy inside the same punctured domain, fixed
on both short physical endpoint tails, retains the EXACT
original proper ideal lift endpoints. This treats BOTH lower-
lower and lower-far arcs simultaneously. Applied to actual
disk compressions fixing the whole compact cap, no Julia
boundary continuity or assumed class invariance is needed.
-/
module
public import GeneralMultibrot.CanonicalActualALRealizationStep
public import GeneralMultibrot.CanonicalActualProperClassHomotopy

@[expose] public section
open Set Filter Topology Complex Function unitInterval Metric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualALRealizationStep
noncomputable section
namespace GeneralMultibrot.CanonicalActualFixedTailHomotopy
set_option maxHeartbeats 1900000

/-- Actual fixed-tail homotopy is lifted over the whole open
parameter square, with prescribed initial lift and exact fixed
tail equality on each horizontal-time slice. -/
theorem actual_fixed_tail_proper_lift {Y:Set ℂ}(hY:IsOpen Y)
    {N:Filter ℂ}{P:ℂ→ℂ}{h e f:ℝ}(A:AF Y N P h)
    {J K:Set ℝ}(α:ProperIdealPath h e f J K)
    (H:C(I×I,ℂ))(hH:∀s:I,∀t∈Ioo (0:I) 1,H (s,t)∈Y)
    (hStart:∀t∈Ioo (0:I) 1,H (0,t)=P (α.path t))
    (hFixed:∃δ>0,∀s t:I,((t:ℝ)<δ∨1-δ<(t:ℝ))→H (s,t)=H (0,t)):
    ∃β:ProperIdealPath h e f J K,β.path 0=α.path 0∧β.path 1=α.path 1∧
      ∀t∈Ioo (0:I) 1,P (β.path t)=H (1,t):=by
  classical
  obtain ⟨δ,hδ,hFix⟩:=hFixed
  let J₀:=Ioo (0:ℝ) 1
  let t₀:J₀:=⟨1/2,by norm_num,by norm_num⟩
  letI:ContractibleSpace J₀:=(convex_Ioo (0:ℝ) 1).contractibleSpace ⟨t₀.val,t₀.property⟩
  letI:LocallyPathConnectedSpace J₀:=(convex_Ioo (0:ℝ) 1).locallyPathConnectedSpace
  letI:ContractibleSpace I:=(convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by norm_num,by norm_num⟩
  letI:LocallyPathConnectedSpace I:=(convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  let b:J₀→I:=fun t=>⟨t.1,t.2.1.le,t.2.2.le⟩
  have hb:Continuous b:=continuous_subtype_val.subtype_mk _
  have hbI(t:J₀):b t∈Ioo (0:I) 1:=t.2
  let T:C(I×J₀,Y):=⟨fun q=>⟨H (q.1,b q.2),hH _ _ (hbI q.2)⟩,
    (H.continuous.comp (continuous_fst.prodMk (hb.comp continuous_snd))).subtype_mk _⟩
  let a:J₀→S h:=fun t=>⟨α.path (b t),α.interior _ (hbI t)⟩
  have ha:Continuous a:=(α.path.continuous.comp hb).subtype_mk _
  let C:=(A.actual_cover hY)
  obtain ⟨L,⟨hL0,hL⟩,_⟩:=C.existsUnique_continuousMap_lifts T (0,t₀) (a t₀)
    (Subtype.ext ((hStart _ (hbI t₀)).symm))
  have hLp(s:I)(t:J₀):P (L (s,t))=H (s,b t):=congrArg Subtype.val (congrFun hL (s,t))
  have hInitial:∀t:J₀,L (0,t)=a t:=by
    have he:(A.maps.restrict:S h→Y) ∘ (fun t:J₀=>L (0,t))=(A.maps.restrict:S h→Y) ∘ a := by
      funext t
      apply Subtype.ext
      exact (hLp 0 t).trans (hStart _ (hbI t))
    exact fun t=>congrFun (C.eq_of_comp_eq
      (L.continuous.comp (continuous_const.prodMk continuous_id)) ha he t₀ hL0) t
  have hTail(s:I)(t:J₀)(ht:(t:ℝ)<δ∨1-δ<(t:ℝ)):L (s,t)=a t:=by
    let g:I→S h:=fun s=>L (s,t)
    let j:I→S h:=fun _=>a t
    have he:(A.maps.restrict:S h→Y)∘g=(A.maps.restrict:S h→Y)∘j:=by
      funext s
      apply Subtype.ext
      exact (hLp s t).trans ((hFix s (b t) ht).trans (hStart _ (hbI t)))
    have hEq:=C.eq_of_comp_eq
      (show Continuous g from L.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
      he 0 (hInitial t)
    exact congrFun hEq s
  let g:I→ℂ:=fun t=>if ht:t∈Ioo (0:I) 1 then (L (1,⟨t.1,ht⟩):ℂ) else α.path t
  have gEq(t:I)(ht:(t:ℝ)<δ∨1-δ<(t:ℝ)):g t=α.path t:=by
    by_cases hi:t∈Ioo (0:I) 1
    · rw [show g t=(L (1,⟨t.1,hi⟩):ℂ) from dif_pos hi,hTail _ _ ht]
    · exact dif_neg hi
  have gCont:Continuous g:=by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht:t∈Ioo (0:I) 1
    · have hc:ContinuousOn g (Ioo (0:I) 1):=by
        rw [continuousOn_iff_continuous_restrict]
        exact ((L.continuous.comp (continuous_const.prodMk
          (show Continuous (fun t:(Ioo (0:I) 1)=> (⟨t.1.1,t.2⟩:J₀)) from
            (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))).subtype_val).congr
          (fun t=>by dsimp [g];rw [dif_pos t.2])
      exact hc.continuousAt (isOpen_Ioo.mem_nhds ht)
    · have hEnd:t=0∨t=1:=by
        rcases eq_or_lt_of_le t.2.1 with he|hpos
        · exact Or.inl (Subtype.ext he.symm)
        rcases eq_or_lt_of_le t.2.2 with he|hneg
        · exact Or.inr (Subtype.ext he)
        exact False.elim (ht ⟨hpos,hneg⟩)
      rcases hEnd with rfl|rfl
      · have hEv:∀ᶠ v:I in 𝓝 0,(v:ℝ)<δ:=continuous_subtype_val.continuousAt.eventually
          (gt_mem_nhds (by simpa using hδ))
        exact α.path.continuous.continuousAt.congr (hEv.mono fun v hv=>(gEq v (Or.inl hv)).symm)
      · have hEv:∀ᶠ v:I in 𝓝 1,1-δ<(v:ℝ):=continuous_subtype_val.continuousAt.eventually
          (lt_mem_nhds (by simpa using sub_lt_self (1:ℝ) hδ))
        exact α.path.continuous.continuousAt.congr (hEv.mono fun v hv=>(gEq v (Or.inr hv)).symm)
  have hg0:g 0=α.path 0:=by dsimp [g];rw [dif_neg (by simp)]
  have hg1:g 1=α.path 1:=by dsimp [g];rw [dif_neg (by simp)]
  let β:ProperIdealPath h e f J K:=⟨⟨g,gCont⟩,
    fun t ht=>by change g t∈S h;rw [show g t=(L (1,⟨t.1,ht⟩):ℂ) from dif_pos ht];exact (L _).2,
    by change (g 0).re∈J∧(g 0).im=e;rw [hg0];exact α.start,
    by change (g 1).re∈K∧(g 1).im=f;rw [hg1];exact α.finish⟩
  refine ⟨β,hg0,hg1,?_⟩
  intro t ht
  change P (g t)=H (1,t)
  rw [show g t=(L (1,⟨t.1,ht⟩):ℂ) from dif_pos ht]
  exact hLp _ _

/-- All genuine horizontal side classes survive any actual
fixed-tail homotopy of their completed representatives, with
the same original intrinsic class, not only a flower class. -/
theorem actual_intrinsic_rep_fixed_tail_homotopy {ι:Type*}
    {Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (K:Sys Y N P h)(hY:IsOpen Y){b:ℕ}(l u:ι→Fin b→ℝ)
    (x:IntrinsicClass P h b)(γ δ:C(I,ℂ))
    (H:C(I×I,ℂ))(h0:∀t,H (0,t)=γ t)(h1:∀t,H (1,t)=δ t)
    (hH:∀s:I,∀t∈Ioo (0:I) 1,H (s,t)∈Y)
    (hFixed:∃ε>0,∀s t:I,((t:ℝ)<ε∨1-ε<(t:ℝ))→H (s,t)=H (0,t))
    (hx:actualIntrinsicPathRep l u x γ):
    actualIntrinsicPathRep l u x δ:=by
  rcases x with q|D
  · obtain ⟨D,he,α,hα,hPath,y,hy,hyLim⟩:=hx
    obtain ⟨β,hβ₀,hβ₁,hβ⟩:=actual_fixed_tail_proper_lift hY (K.af D.arc.e) α H hH
      (fun t ht=>(h0 t).trans (hPath t ht).symm) hFixed
    exact ⟨D,he,β,hβ₀.symm ▸ hα,fun t ht=>(hβ t ht).trans (h1 t),y,hy,hβ₁.symm ▸ hyLim⟩
  · obtain ⟨n,α,hα,hα',hPath⟩:=hx
    obtain ⟨β,hβ₀,hβ₁,hβ⟩:=actual_fixed_tail_proper_lift hY (K.af D.endId) α H hH
      (fun t ht=>(h0 t).trans (hPath t ht).symm) hFixed
    exact ⟨n,β,hβ₀.symm ▸ hα,hβ₁.symm ▸ hα',fun t ht=>(hβ t ht).trans (h1 t)⟩

/-- True side-trivial or hop gaps retain BOTH original translated
real endpoint intervals under a fixed-tail physical homotopy. -/
theorem actual_trivial_hop_fixed_tail_homotopy {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(K:Sys Y N P h)(hY:IsOpen Y){b:ℕ}(l u:ι→Fin b→ℝ)
    (γ δ:C(I,ℂ))(H:C(I×I,ℂ))(h0:∀t,H (0,t)=γ t)(h1:∀t,H (1,t)=δ t)
    (hH:∀s:I,∀t∈Ioo (0:I) 1,H (s,t)∈Y)
    (hFixed:∃ε>0,∀s t:I,((t:ℝ)<ε∨1-ε<(t:ℝ))→H (s,t)=H (0,t))
    (hx:actualTrivialOrHopRep (P:=P) (h:=h) l u γ):
    actualTrivialOrHopRep (P:=P) (h:=h) l u δ:=by
  obtain ⟨e,j,k,n,m,α,hα,hα',hPath,hHop⟩:=hx
  obtain ⟨β,hβ₀,hβ₁,hβ⟩:=actual_fixed_tail_proper_lift hY (K.af e) α H hH
    (fun t ht=>(h0 t).trans (hPath t ht).symm) hFixed
  refine ⟨e,j,k,n,m,β,?_,?_,fun t ht=>(hβ t ht).trans (h1 t),hHop⟩
  · rwa [hβ₀]
  · rwa [hβ₁]

/-- Exact side-trivial status propagates for every original fine
gap, giving the finite non-side-trivial census after compression. -/
theorem actual_trivial_side_fixed_tail_homotopy {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}
    {P:ι→ℂ→ℂ}{h:ι→ℝ}(K:Sys Y N P h)(hY:IsOpen Y){b:ℕ}(l u:ι→Fin b→ℝ)
    (γ δ:C(I,ℂ))(H:C(I×I,ℂ))(h0:∀t,H (0,t)=γ t)(h1:∀t,H (1,t)=δ t)
    (hH:∀s:I,∀t∈Ioo (0:I) 1,H (s,t)∈Y)
    (hFixed:∃ε>0,∀s t:I,((t:ℝ)<ε∨1-ε<(t:ℝ))→H (s,t)=H (0,t))
    (hx:actualSideTrivialRep (P:=P) (h:=h) l u γ):
    actualSideTrivialRep (P:=P) (h:=h) l u δ:=by
  obtain ⟨e,j,n,α,hα,hα',hPath⟩:=hx
  obtain ⟨β,hβ₀,hβ₁,hβ⟩:=actual_fixed_tail_proper_lift hY (K.af e) α H hH
    (fun t ht=>(h0 t).trans (hPath t ht).symm) hFixed
  refine ⟨e,j,n,β,?_,?_,fun t ht=>(hβ t ht).trans (h1 t)⟩
  · rwa [hβ₀]
  · rwa [hβ₁]

end GeneralMultibrot.CanonicalActualFixedTailHomotopy
