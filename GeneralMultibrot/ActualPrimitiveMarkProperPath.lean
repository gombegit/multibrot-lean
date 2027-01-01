/- Every genuinely ended physical proper path has a canonical
marked arc class or is genuinely trivial. Both-end low lifts are
classified by the actual covering transition and Sys.dich. A deck
transition gives an explicit proper compression inside the same
physical annular end; no assumed combinatorial Seg labels. -/
module
public import GeneralMultibrot.ActualPrimitiveCanonicalHomotopyIff
public import GeneralMultibrot.PrimitiveCanonicalProperNontrivial
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.PrimitiveCanonicalProperClass GeneralMultibrot.PrimitiveCanonicalProperNontrivial
open GeneralMultibrot.RouteArcCount
namespace GeneralMultibrot.ActualPrimitiveMarkProperPath
set_option maxHeartbeats 4000000

variable {ι:Type}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}(H:Sys Y N P h)(L:LowSystem H)

/-- Low-lift continuation along an actual compact path segment, not
global periodic injectivity of the canonical cover. -/
theorem actual_low_lift_stays_between (e:ι)(u:C(J,ℂ))(hu:∀t,u t∈S (h e))
    (a b:J)(ha:u a∈S (L.k e))
    (hLow:∀t:J,(t:ℝ)∈uIcc (a:ℝ) (b:ℝ)→P e (u t)∈P e '' S (L.k e)):
    u b∈S (L.k e):=by
  let r:unitInterval→ℝ:=fun s=>(1-(s:ℝ))*(a:ℝ)+(s:ℝ)*(b:ℝ)
  have hr(s:unitInterval):r s∈Ioo (0:ℝ) 1:=(convex_Ioo 0 1) a.2 b.2 (sub_nonneg.2 s.2.2) s.2.1 (by ring)
  let q:C(unitInterval,J):=⟨fun s=>⟨r s,hr s⟩,(show Continuous r from by unfold r;fun_prop).subtype_mk _⟩
  have hqa:q 0=a:=Subtype.ext (by simp [q,r])
  have hqb:q 1=b:=Subtype.ext (by simp [q,r])
  have hq(s:unitInterval):(q s:ℝ)∈uIcc (a:ℝ) (b:ℝ):=
    (convex_Icc _ _) (left_mem_uIcc) (right_mem_uIcc) (sub_nonneg.2 s.2.2) s.2.1 (by ring)
  have h:=L.stays e (u.comp q) (fun s=>hu _) (fun s=>hLow (q s) (hq s)) (by rw [ContinuousMap.comp_apply,hqa];exact ha) 1
  simpa only [ContinuousMap.comp_apply,hqb] using h

include H in
/-- A physical path whose actual lift has both ends low in the
same annular chart is genuinely properly trivial. The proper
compression works for every compact physical core. -/
theorem actual_both_low_trivial (e:ι)(γ:J→Y)(u:C(J,ℂ))
    (hu:∀t,u t∈S (h e))(hproj:∀t,P e (u t)=(γ t:ℂ))
    (hStart:∀ε>0,∃r>0,∀t:J,(t:ℝ)<r→(u t).im<ε)
    (hFinish:∀ε>0,∃r>0,∀t:J,1-r<(t:ℝ)→(u t).im<ε)
    (hCompact:∀C:Set Y,IsCompact C→∀i,(Subtype.val '' C)ᶜ∈N i):
    PTriv γ:=by
  intro C hC
  obtain ⟨ε,hε,hCut⟩:=(H.af e).low (Subtype.val '' C)ᶜ (hCompact C hC e)
  let lam:=min 1 (ε/(h e))/2
  have hlam:0<lam:=half_pos (lt_min one_pos (div_pos hε (H.pos e)))
  have hlam1:lam<1:=(half_lt_self (lt_min one_pos (div_pos hε (H.pos e)))).trans_le (min_le_left _ _)
  have hlame:lam<ε/(h e):=(half_lt_self (lt_min one_pos (div_pos hε (H.pos e)))).trans_le (min_le_right _ _)
  let f:unitInterval→ℝ:=fun s=>1-(s:ℝ)*(1-lam)
  have hf(s:unitInterval):0<f s∧f s≤1:=by
    dsimp [f]
    have h1:=mul_le_mul_of_nonneg_right s.2.2 (sub_nonneg.2 hlam1.le)
    have h2:=mul_nonneg s.2.1 (sub_nonneg.2 hlam1.le)
    constructor <;> linarith
  let W:unitInterval×J→ℂ:=fun st=>((u st.2).re:ℂ)+((f st.1*(u st.2).im:ℝ):ℂ)*I
  have hWm(st:unitInterval×J):W st∈S (h e):=by
    change 0<(W st).im∧(W st).im<h e
    have he:(W st).im=f st.1*(u st.2).im:=by simp [W]
    rw [he]
    exact ⟨mul_pos (hf st.1).1 (hu st.2).1,(mul_le_of_le_one_left (hu st.2).1.le (hf st.1).2).trans_lt (hu st.2).2⟩
  have hWc:Continuous W:=by unfold W f;fun_prop
  let F:unitInterval×J→Y:=fun st=>⟨P e (W st),(H.af e).maps (hWm st)⟩
  have hFc:Continuous F:=((H.af e).diff.continuousOn.comp_continuous hWc hWm).subtype_mk _
  let γ':J→Y:=fun t=>F (1,t)
  have h0(t:J):F (0,t)=γ t:=by
    apply Subtype.ext
    change P e (W (0,t))=(γ t:ℂ)
    have he:W (0,t)=u t:=by simp [W,f,Complex.re_add_im]
    rw [he,hproj]
  have hAvoid(t:J):γ' t∉C:=by
    intro ht
    have hφ:((W (1,t)).im)<ε:=by
      change (W (1,t)).im<ε
      have hIm:(W (1,t)).im=lam*(u t).im:=by simp [W,f]
      rw [hIm]
      exact (mul_lt_mul_of_pos_left (hu t).2 hlam).trans ((lt_div_iff₀ (H.pos e)).1 hlame)
    exact hCut _ (hWm _) hφ ⟨γ' t,ht,rfl⟩
  refine ⟨γ',⟨F,?_,h0,fun _=>rfl⟩,hAvoid⟩
  refine isProperMap_iff_isCompact_preimage.2 ⟨hFc,fun C' hC'=>?_⟩
  obtain ⟨ε',hε',hCut'⟩:=(H.af e).low (Subtype.val '' C')ᶜ (hCompact C' hC' e)
  obtain ⟨r,hr,hR⟩:=hStart ε' hε'
  obtain ⟨s,hs,hS⟩:=hFinish ε' hε'
  let a:=min r (1/4)
  let b:=min s (1/4)
  have ha:0<a:=lt_min hr (by norm_num)
  have hb:0<b:=lt_min hs (by norm_num)
  let T:Set J:=Subtype.val ⁻¹' Icc a (1-b)
  have hT:IsCompact T:=by
    rw [Subtype.isCompact_iff,Subtype.image_preimage_coe]
    rw [inter_eq_right.2 (show Icc a (1-b)⊆J from fun t ht=>⟨ha.trans_le ht.1,ht.2.trans_lt (by linarith)⟩)]
    exact isCompact_Icc
  refine (isCompact_univ.prod hT).of_isClosed_subset (hC'.isClosed.preimage hFc) ?_
  intro st hst
  have hCim:P e (W st)∈Subtype.val '' C':=⟨F st,hst,rfl⟩
  have hIm:(W st).im≤(u st.2).im:=by
    have he:(W st).im=f st.1*(u st.2).im:=by simp [W]
    rw [he]
    exact mul_le_of_le_one_left (hu _).1.le (hf _).2
  refine ⟨trivial,?_⟩
  constructor
  · by_contra! hn;exact hCut' _ (hWm _) (hIm.trans_lt (hR _ (hn.trans_le (min_le_left _ _)))) hCim
  · by_contra! hn
    have he:1-s<(st.2:ℝ):=by have hb':b≤s:=min_le_left _ _;linarith
    exact hCut' _ (hWm _) (hIm.trans_lt (hS _ he)) hCim

include H L in
/-- Exact representation of every genuinely ended nontrivial path
in the physical punctured surface by a canonical marked Arc. The
end-tail assumptions hold for actual low collar extensions of every
finite physical source segment. -/
theorem actual_nontrivial_proper_path_marking (hY:IsOpen Y)
    (e f:ι)(γ:J→Y)(hγ:Continuous γ)
    (hStart:∀ε>0,∃r>0,∀t:J,(t:ℝ)<r→(γ t:ℂ)∈P e '' S ε)
    (hFinish:∀ε>0,∃r>0,∀t:J,1-r<(t:ℝ)→(γ t:ℂ)∈P f '' S ε)
    (hCompact:∀C:Set Y,IsCompact C→∀i,(Subtype.val '' C)ᶜ∈N i)
    (hNon:¬PTriv γ):
    ∃ a:Arc P h,∃ A:MarkedPath (Y:=Y) a,a.e=e∧a.f=f∧A.path=γ:=by
  obtain ⟨r,hr,hR⟩:=hStart (L.k e) (L.pos e)
  obtain ⟨t₀,ht₀,_⟩:=choose_low_time hr (show 0<(1:ℝ)/4 by norm_num)
  obtain ⟨z,hz,hze⟩:=hR t₀ ht₀
  have hzH:z∈S (h e):=S_mono ((L.half e).trans (half_le_self (H.pos e).le)) hz
  letI:ContractibleSpace J:=(convex_Ioo (0:ℝ) 1).contractibleSpace ⟨t₀.val,t₀.property⟩
  letI:LocallyPathConnectedSpace J:=(convex_Ioo (0:ℝ) 1).locallyPathConnectedSpace
  obtain ⟨G,⟨hG0,hG⟩,_⟩:=(H.af e).actual_cover hY |>.existsUnique_continuousMap_lifts
    ⟨γ,hγ⟩ t₀ ⟨z,hzH⟩ (Subtype.ext hze)
  let u:C(J,ℂ):=⟨fun t=>G t,G.continuous.subtype_val⟩
  have hu(t:J):u t∈S (h e):=(G t).2
  have hp(t:J):P e (u t)=(γ t:ℂ):=congrArg Subtype.val (congrFun hG t)
  have hU0:u t₀∈S (L.k e):=by change (G t₀:ℂ)∈S (L.k e);rw [hG0];exact hz
  have huL(t:J)(ht:(t:ℝ)<r):u t∈S (L.k e):=
    actual_low_lift_stays_between H L e u hu t₀ t hU0 (fun v hv=>by
      rw [hp];exact hR _ (hv.2.trans_lt (max_lt ht₀ ht)))
  have huStart(ε:ℝ)(hε:0<ε):∃s>0,∀t:J,(t:ℝ)<s→(u t).im<ε:=by
    obtain ⟨s,hs,hS⟩:=hStart (min ε (L.k e)) (lt_min hε (L.pos e))
    refine ⟨min r s,lt_min hr hs,fun t ht=>?_⟩
    obtain ⟨w,hw,hwe⟩:=hS t (ht.trans_le (min_le_right _ _))
    have hwL:w∈S (L.k e):=S_mono (min_le_right _ _) hw
    obtain ⟨k,hk⟩:=L.fibers e _ (huL t (ht.trans_le (min_le_left _ _))) _ hwL ((hp t).trans hwe.symm)
    have him:=congrArg Complex.im hk
    simp at him
    exact him ▸ hw.2.trans_le (min_le_left _ _)
  obtain ⟨s,hs,hS⟩:=hFinish (L.k f) (L.pos f)
  obtain ⟨t₁,ht₁,_⟩:=choose_high_time hs (show 0<(1:ℝ)/4 by norm_num)
  obtain ⟨w,hw,hwe⟩:=hS t₁ ht₁
  have hwH:w∈S (h f):=S_mono ((L.half f).trans (half_le_self (H.pos f).le)) hw
  obtain ⟨T,R,Q,hQ⟩:=(H.af e).exists_lift (H.af f) (hu t₁) hwH ((hp t₁).trans hwe.symm)
  let v:C(J,ℂ):=⟨T∘u,Q.d.continuousOn.comp_continuous u.continuous hu⟩
  have hv(t:J):v t∈S (h f):=Q.m (hu t)
  have hvp(t:J):P f (v t)=(γ t:ℂ):=(Q.c _ (hu t)).trans (hp t)
  have hv0:v t₁∈S (L.k f):=by change T (u t₁)∈S (L.k f);rw [hQ];exact hw
  have hvL(t:J)(ht:1-s<(t:ℝ)):v t∈S (L.k f):=
    actual_low_lift_stays_between H L f v hv t₁ t hv0 (fun q hq=>by
      rw [hvp];exact hS _ ((lt_min ht₁ ht).trans_le hq.1))
  have hvEnd(ε:ℝ)(hε:0<ε):∃r'>0,∀t:J,1-r'<(t:ℝ)→(v t).im<ε:=by
    obtain ⟨r',hr',hR'⟩:=hFinish (min ε (L.k f)) (lt_min hε (L.pos f))
    refine ⟨min s r',lt_min hs hr',fun t ht=>?_⟩
    have htS:1-s<(t:ℝ):=by have hb:=min_le_left s r';linarith
    have htR:1-r'<(t:ℝ):=by have hb:=min_le_right s r';linarith
    obtain ⟨w',hw',hw'e⟩:=hR' t htR
    obtain ⟨k,hk⟩:=L.fibers f _ (hvL t htS) _ (S_mono (min_le_right _ _) hw')
      ((hvp t).trans hw'e.symm)
    have him:=congrArg Complex.im hk
    simp at him
    exact him ▸ hw'.2.trans_le (min_le_left _ _)
  rcases H.dich Q with hn|⟨he,k,hDeck⟩
  · let a:Arc P h:=⟨e,f,T,R,Q,hn⟩
    exact ⟨a,⟨γ,u,hu,hp,huStart,hvEnd⟩,rfl,rfl,rfl⟩
  · have huEnd(ε:ℝ)(hε:0<ε):∃r'>0,∀t:J,1-r'<(t:ℝ)→(u t).im<ε:=by
      obtain ⟨r',hr',hV⟩:=hvEnd ε hε
      refine ⟨r',hr',fun t ht=>?_⟩
      have h:=hV t ht
      change (T (u t)).im<ε at h
      simpa [hDeck _ (hu t)] using h
    exact False.elim (hNon (actual_both_low_trivial H e γ u hu hp huStart huEnd hCompact))

end GeneralMultibrot.ActualPrimitiveMarkProperPath
