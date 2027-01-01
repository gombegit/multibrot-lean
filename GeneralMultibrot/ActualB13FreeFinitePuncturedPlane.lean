/- Strengthen the established RoutePunctB finite-plane rank
proof to actual freeness using full van Kampen, not just
generation. The geometric shear and half-plane cover are the
same verified ones used by the original rank proof. -/
module
public import GeneralMultibrot.ActualB13FreeFundamentalBasic
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.RoutePunct GeneralMultibrot.RouteOrder
open scoped Finset
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3800000

theorem actual_free_pi1_left (n:ℕ):∀P:Finset ℂ,#P=n→InjOn re (P:Set ℂ)→
    ∀b:ℝ,(∀p∈P,p.re<b)→∀z:↥({z:ℂ|z.re<b}\P),
      IsFreeGroup (FundamentalGroup ↥({z:ℂ|z.re<b}\P) z):=by
  classical
  induction n with
  | zero=>
    intro P hP _ b _ z
    have hEqP:P=∅:=Finset.card_eq_zero.1 hP
    subst P
    have hcv:Convex ℝ ({z:ℂ|z.re<b}\(∅:Finset ℂ)):=by
      rw[Finset.coe_empty,sdiff_empty]
      exact cv_lt b
    exact actual_free_pi1_convex hcv z
  | succ n ih=>
    intro P hP hinj b hb z
    obtain ⟨m,hm,hmax⟩:=P.exists_max_image re (Finset.card_pos.1 (by omega))
    set P' := P.erase m with hP'
    have hlt:∀p∈P',p.re<m.re:=fun p hp=>
      (hmax p (Finset.mem_of_mem_erase hp)).lt_of_ne fun h=>
        Finset.ne_of_mem_erase hp (hinj (Finset.mem_of_mem_erase hp) hm h)
    obtain ⟨c,hc,hcP⟩:=exists_lt_fin P' hlt
    set d:=(c+m.re)/2 with hd
    let A:= {z:ℂ|z.re<d}\(P':Set ℂ)
    let B:= ({z:ℂ|c<z.re}∩{z:ℂ|z.re<b})\{m}
    have hCard:#P'=n:=by rw[hP',Finset.card_erase_of_mem hm,hP];rfl
    have hInj:InjOn re (P':Set ℂ):=hinj.mono (Finset.coe_subset.2 (Finset.erase_subset _ _))
    have hdP:∀p∈P',p.re<d:=fun p hp=>(hcP p hp).trans (by linarith)
    have hFreeA:∀w:A,IsFreeGroup (FundamentalGroup A w):=ih P' hCard hInj d hdP
    have hFreeB:∀w:B,IsFreeGroup (FundamentalGroup B w):=
      actual_free_pi1_convex_puncture ((cv_gt c).inter (cv_lt b))
        ((op_gt c).inter (op_lt b)) (a:=m) ⟨hc,hb m hm⟩
    have hA:IsPathConnected A:=isPathConnected_iff_pathConnectedSpace.2 (gen_left n P' hCard hInj d hdP).1
    have hB:IsPathConnected B:=isPathConnected_iff_pathConnectedSpace.2
      (gen_punct ((cv_gt c).inter (cv_lt b)) ((op_gt c).inter (op_lt b)) (a:=m) ⟨hc,hb m hm⟩).1
    have hmb:=hb m hm
    have hPm:∀z:ℂ,z∈(P:Set ℂ)↔z=m∨z∈(P':Set ℂ):=fun z=>by
      rw[Finset.mem_coe,Finset.mem_coe,hP',Finset.mem_erase]
      by_cases h:z=m
      · simp[h,hm]
      · simp[h]
    have hAB:A∩B={z:ℂ|c<z.re}∩{z:ℂ|z.re<d}:=by
      ext z
      constructor
      · rintro ⟨⟨h,-⟩,⟨h',-⟩,-⟩;exact ⟨h',h⟩
      · rintro ⟨h,h'⟩
        simp only[mem_ofPred_eq] at h h'
        exact ⟨⟨h',fun hz=>(hcP z hz).not_gt h⟩,⟨h,by simp only[mem_ofPred_eq];linarith⟩,
          fun hz=>by rw[mem_singleton_iff.1 hz] at h';linarith⟩
    have hUnion:A∪B={z:ℂ|z.re<b}\(P:Set ℂ):=by
      ext z
      simp only[A,B,mem_union,Set.mem_sdiff,mem_inter_iff,mem_ofPred_eq,mem_singleton_iff,hPm]
      constructor
      · rintro (⟨h,h'⟩|⟨⟨h,h'⟩,h''⟩)
        · exact ⟨by linarith,fun hz=>hz.elim (fun hz=>by rw[hz] at h;linarith) h'⟩
        · exact ⟨h',fun hz=>hz.elim h'' fun hz=>(hcP z hz).not_gt h⟩
      · rintro ⟨h,h'⟩
        rw[not_or] at h'
        by_cases hz:z.re<d
        · exact Or.inl ⟨hz,h'.2⟩
        · exact Or.inr ⟨⟨by linarith,h⟩,h'.1⟩
    have hABs:IsSimplyConnected (A∩B):=by
      rw[hAB]
      exact ((cv_gt c).inter (cv_lt d)).isSimplyConnected (strip_pc (by linarith)).nonempty
    have hFree:=actual_free_pi1_union ((op_lt d).sdiff P'.finite_toSet.isClosed)
      (((op_gt c).inter (op_lt b)).sdiff isClosed_singleton) hA hB hABs hFreeA hFreeB
    rw[hUnion] at hFree
    exact hFree z

theorem actual_free_pi1_plane_injective (P:Finset ℂ)(h:InjOn re (P:Set ℂ))
    (p:↥(P:Set ℂ)ᶜ):IsFreeGroup (FundamentalGroup ↥(P:Set ℂ)ᶜ p):=by
  obtain ⟨c,hc⟩:∃c:ℝ,∀p∈P,p.re<c:=by
    obtain ⟨c,hc⟩:=(P.finite_toSet.image re).bddAbove
    exact ⟨c+1,fun p hp=>(hc (mem_image_of_mem re hp)).trans_lt (lt_add_one c)⟩
  let A:={z:ℂ|z.re<c+1}\(P:Set ℂ)
  let B:={z:ℂ|c<z.re}
  have hA:IsPathConnected A:=isPathConnected_iff_pathConnectedSpace.2
    (gen_left P.card P rfl h (c+1) fun p hp=>(hc p hp).trans (lt_add_one c)).1
  have hB:IsPathConnected B:=(cv_gt c).isPathConnected ⟨((c+1:ℝ):ℂ),by simp⟩
  have hFreeA:∀q:A,IsFreeGroup (FundamentalGroup A q):=
    actual_free_pi1_left P.card P rfl h (c+1) fun p hp=>(hc p hp).trans (lt_add_one c)
  have hFreeB:∀q:B,IsFreeGroup (FundamentalGroup B q):=actual_free_pi1_convex (cv_gt c)
  have hAB:A∩B={z:ℂ|c<z.re}∩{z:ℂ|z.re<c+1}:=by
    ext z
    constructor
    · rintro ⟨⟨h,-⟩,h'⟩;exact ⟨h',h⟩
    · rintro ⟨h,h'⟩;exact ⟨⟨h',fun hz=>(hc z hz).not_gt h⟩,h⟩
  have hUnion:A∪B=(P:Set ℂ)ᶜ:=by
    ext z
    constructor
    · rintro (h|h)
      exacts[h.2,fun hz=>(hc z hz).not_gt h]
    · intro h
      by_cases hz:z.re<c+1
      · exact Or.inl ⟨hz,h⟩
      · right;change c<z.re;linarith
  have hABs:IsSimplyConnected (A∩B):=by
    rw[hAB]
    exact ((cv_gt c).inter (cv_lt (c+1))).isSimplyConnected (strip_pc (lt_add_one c)).nonempty
  have hFree:=actual_free_pi1_union ((op_lt _).sdiff P.finite_toSet.isClosed) (op_gt c)
    hA hB hABs hFreeA hFreeB
  rw[hUnion] at hFree
  exact hFree p

theorem actual_free_pi1_finite_punctured_plane {P:Set ℂ}(hP:P.Finite)(p:↥Pᶜ):
    IsFreeGroup (FundamentalGroup ↥Pᶜ p):=by
  classical
  lift P to Finset ℂ using hP
  obtain ⟨t,ht⟩:=exists_shear P
  have h0:(1+t*Complex.I:ℂ)≠0:=fun h=>by have e:=congrArg re h;simp at e
  let e:ℂ≃ₜℂ:=Homeomorph.mulLeft₀ _ h0
  have hInj:InjOn re (P.image e:Set ℂ):=by
    rw[Finset.coe_image]
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ h
    exact congrArg e (ht ha hb h)
  let E:↥(P:Set ℂ)ᶜ≃ₜ↥(P.image e:Set ℂ)ᶜ:=e.sets (by
    rw[Finset.coe_image,preimage_compl,preimage_image_eq _ e.injective])
  haveI:IsFreeGroup (FundamentalGroup ↥(P.image e:Set ℂ)ᶜ (E p)):=
    actual_free_pi1_plane_injective (P.image e) hInj (E p)
  exact IsFreeGroup.ofMulEquiv
    (FundamentalGroup.homeomorphMulEquivOfEq E (rfl:E p=E p)).symm

end GeneralMultibrot.ActualNormalizedFilledEnd
