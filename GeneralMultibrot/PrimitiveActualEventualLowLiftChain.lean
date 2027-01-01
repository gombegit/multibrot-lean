/- Consolidated unbuilt exact source drafts. Namespaces unchanged; SHA archived. -/
module
public import GeneralMultibrot.ActualPrimitiveMarkProperPath
public import GeneralMultibrot.ActualPrimitiveTrivialGapCompression
@[expose] public section
section
/- Exact unbuilt source PrimitiveActualLowMiddleLift.lean SHA256 b2534eb8ececf57070093e5a329b30827d584e269c80f1b59972187ba06dc235; original archived. -/
noncomputable section
open Set Filter Topology Complex Function
open scoped Classical unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.ActualPrimitiveMarkProperPath
open GeneralMultibrot.RouteArcCount
namespace GeneralMultibrot.PrimitiveActualLowMiddleLift
set_option maxHeartbeats 2000000
variable {ι:Type}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
variable (H:Sys Y N P h)(L:LowSystem H)(hY:IsOpen Y)
variable (e f:ι)(β:J→Y)(hβ:Continuous β)
variable (T:ℂ→ℂ)(hTc:ContinuousOn T (S (h e)))(hTm:MapsTo T (S (h e)) (S (h f)))
variable (hTP:∀z∈S (h e),P f (T z)=P e z)
variable (hStart:∀ε>0,∃r>0,∀t:J,(t:ℝ)<r→(β t:ℂ)∈P e '' S ε)
variable (hFinish:∀ε>0,∃r>0,∀t:J,1-r<(t:ℝ)→(β t:ℂ)∈P f '' S ε)

def between (a b:J)(s:unitInterval):J:=
  ⟨(a:ℝ)+(s:ℝ)*((b:ℝ)-a), by
    have he:(a:ℝ)+(s:ℝ)*((b:ℝ)-a)=(1-(s:ℝ))*(a:ℝ)+(s:ℝ)*(b:ℝ):=by ring
    rw [he];exact convex_Ioo (0:ℝ) 1 a.property b.property (sub_nonneg.2 s.property.2) s.property.1 (by ring)⟩
theorem between_cont (a b:J):Continuous (between a b):=by unfold between;fun_prop
@[simp] theorem between_zero (a b:J):between a b 0=a:=Subtype.ext (by simp [between])
@[simp] theorem between_one (a b:J):between a b 1=b:=Subtype.ext (by simp [between])

include hY hβ hTc hTm hTP hStart hFinish in
theorem actual_full_low_lift_from_middle (a b:J)
    (hLo:∀t:J,(t:ℝ)≤a→β t∈O H L e)
    (hHi:∀t:J,(b:ℝ)≤t→β t∈O H L f)
    (g:C(unitInterval,↥(S (h e))))(hg:∀s:unitInterval,P e (g s).val=(β (between a b s):ℂ))
    (hg0:(g 0).val∈S (L.k e))(hg1:T (g 1).val∈S (L.k f)):
    ∃u:C(J,ℂ),(∀t,u t∈S (h e))∧(∀t,P e (u t)=(β t:ℂ))∧
      (∀ε>0,∃r>0,∀t:J,(t:ℝ)<r→(u t).im<ε)∧
      (∀ε>0,∃r>0,∀t:J,1-r<(t:ℝ)→(T (u t)).im<ε):=by
  letI:ContractibleSpace J:=(convex_Ioo (0:ℝ) 1).contractibleSpace ⟨a.val,a.property⟩
  letI:LocallyPathConnectedSpace J:=(convex_Ioo (0:ℝ) 1).locallyPathConnectedSpace
  let cov:↥(S (h e))→Y:=fun z=>⟨P e z.val,(H.af e).maps z.property⟩
  have hcov:IsCoveringMap cov:=(H.af e).actual_cover hY
  have hAt:cov (g 0)=β a:=Subtype.ext (by simpa using hg 0)
  obtain ⟨U,⟨hU0,hU⟩,_⟩:=hcov.existsUnique_continuousMap_lifts ⟨β,hβ⟩ a (g 0) hAt
  let u:C(J,ℂ):=⟨fun t=>U t,U.continuous.subtype_val⟩
  have hu(t:J):u t∈S (h e):=(U t).property
  have hP(t:J):P e (u t)=(β t:ℂ):=congrArg Subtype.val (congrFun hU t)
  let Cmid:C(unitInterval,↥(S (h e))):=U.comp ⟨between a b,between_cont a b⟩
  have hMid:∀s:unitInterval,cov (Cmid s)=cov (g s):=by
    intro s
    apply Subtype.ext
    exact (hP (between a b s)).trans (hg s).symm
  have hM0:Cmid 0=g 0:=by change U (between a b 0)=g 0;rw [between_zero];exact hU0
  have hEq:=hcov.eq_of_comp_eq Cmid.continuous g.continuous (funext hMid) 0 hM0
  have hUb:U b=g 1:=by simpa [Cmid] using congrFun hEq 1
  have hUaLow:u a∈S (L.k e):=by change (U a).val∈_;rw [hU0];exact hg0
  have hUbLow:T (u b)∈S (L.k f):=by change T (U b).val∈_;rw [hUb];exact hg1
  let v:C(J,ℂ):=⟨T∘u,hTc.comp_continuous u.continuous hu⟩
  have hv(t:J):v t∈S (h f):=hTm (hu t)
  have hvP(t:J):P f (v t)=(β t:ℂ):=(hTP _ (hu t)).trans (hP t)
  have huL(t:J)(ht:(t:ℝ)≤a):u t∈S (L.k e):=
    actual_low_lift_stays_between H L e u hu a t hUaLow (fun z hz=>by
      rw [hP];exact hLo z (hz.2.trans (max_le le_rfl ht)))
  have hvL(t:J)(ht:(b:ℝ)≤t):v t∈S (L.k f):=
    actual_low_lift_stays_between H L f v hv b t hUbLow (fun z hz=>by
      rw [hvP];exact hHi z ((le_min le_rfl ht).trans hz.1))
  have hSL(ε:ℝ)(hε:0<ε):∃r>0,∀t:J,(t:ℝ)<r→(u t).im<ε:=by
    obtain ⟨r,hr,hR⟩:=hStart (min ε (L.k e)) (lt_min hε (L.pos e))
    refine ⟨min r (a:ℝ),lt_min hr a.property.1,fun t ht=>?_⟩
    obtain ⟨z,hz,hze⟩:=hR t (ht.trans_le (min_le_left _ _))
    obtain ⟨k,hk⟩:=L.fibers e _ (huL t (ht.trans_le (min_le_right _ _)).le)
      _ (S_mono (min_le_right _ _) hz) ((hP t).trans hze.symm)
    have him:=congrArg Complex.im hk
    simp at him
    exact him ▸ hz.2.trans_le (min_le_left _ _)
  have hTL(ε:ℝ)(hε:0<ε):∃r>0,∀t:J,1-r<(t:ℝ)→(T (u t)).im<ε:=by
    obtain ⟨r,hr,hR⟩:=hFinish (min ε (L.k f)) (lt_min hε (L.pos f))
    refine ⟨min r (1-(b:ℝ)),lt_min hr (sub_pos.2 b.property.2),fun t ht=>?_⟩
    have htR:1-r<(t:ℝ):=by linarith [min_le_left r (1-(b:ℝ))]
    have htB:(b:ℝ)≤t:=by linarith [min_le_right r (1-(b:ℝ))]
    obtain ⟨z,hz,hze⟩:=hR t htR
    obtain ⟨k,hk⟩:=L.fibers f _ (hvL t htB) _ (S_mono (min_le_right _ _) hz) ((hvP t).trans hze.symm)
    have him:=congrArg Complex.im hk
    simp at him
    exact him ▸ hz.2.trans_le (min_le_left _ _)
  exact ⟨u,hu,hP,hSL,hTL⟩
end GeneralMultibrot.PrimitiveActualLowMiddleLift

end

section
/- Exact unbuilt source PrimitiveActualTrivialLowLift.lean SHA256 6a4efabc36e790aeb8bdd686281bce596ecb7733a7994a547a175a09ab34c4bf; original archived. -/
noncomputable section
open Set Filter Topology Complex Function
open scoped Classical unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.ActualPrimitiveMarkProperPath
open GeneralMultibrot.ActualPrimitiveTrivialGapCompression
open GeneralMultibrot.RouteArcCount
namespace GeneralMultibrot.PrimitiveActualTrivialLowLift
set_option maxHeartbeats 2200000
variable {ι:Type}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
variable (H:Sys Y N P h)(L:LowSystem H)(hY:IsOpen Y)
variable (e f:ι)(β:J→Y)
variable (hLo:∃r>0,∀t:J,(t:ℝ)<r→β t∈O H L e)
variable (hHi:∃r>0,∀t:J,1-r<(t:ℝ)→β t∈O H L f)

include hY hLo hHi in
theorem actual_trivial_has_both_low (hT:PTriv β):
    e=f∧∃u:C(J,ℂ),(∀t,u t∈S (h e))∧(∀t,P e (u t)=(β t:ℂ))∧
      (∃r>0,∀t:J,(t:ℝ)<r→u t∈S (L.k e))∧
      (∃r>0,∀t:J,1-r<(t:ℝ)→u t∈S (L.k e)):=by
  obtain ⟨he,G,hG,hG0,hG1,⟨r,hr,hR⟩,⟨s,hs,hS⟩⟩:=actual_trivial_contraction H L β e f hLo hHi hT
  obtain ⟨t₀,ht₀,_⟩:=choose_low_time hr (show 0<(1:ℝ)/4 by norm_num)
  obtain ⟨z,hz,hzP⟩:=hR 0 t₀ ht₀
  have hzH:z∈S (h e):=S_mono ((L.half e).trans (half_le_self (H.pos e).le)) hz
  letI:ContractibleSpace J:=(convex_Ioo (0:ℝ) 1).contractibleSpace ⟨t₀.val,t₀.property⟩
  letI:LocallyPathConnectedSpace J:=(convex_Ioo (0:ℝ) 1).locallyPathConnectedSpace
  letI:ContractibleSpace unitInterval:=(convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by norm_num,by norm_num⟩
  letI:LocallyPathConnectedSpace unitInterval:=(convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  obtain ⟨V,⟨hV0,hV⟩,_⟩:=(H.af e).actual_cover hY |>.existsUnique_continuousMap_lifts
    ⟨G,hG.continuous⟩ (0,t₀) ⟨z,hzH⟩ (Subtype.ext hzP)
  let W:C(unitInterval×J,ℂ):=⟨fun st=>V st,V.continuous.subtype_val⟩
  have hW(st:unitInterval×J):W st∈S (h e):=(V st).property
  have hWP(st:unitInterval×J):P e (W st)=(G st:ℂ):=congrArg Subtype.val (congrFun hV st)
  have hW0:W (0,t₀)=z:=congrArg Subtype.val hV0
  let U₀:C(unitInterval,ℂ):=⟨fun a=>W (a,t₀),W.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hU₀:U₀ 0∈S (L.k e):=by change W (0,t₀)∈_;rw [hW0];exact hz
  have hU₁:W (1,t₀)∈S (L.k e):=
    L.stays e U₀ (fun a=>hW _) (fun a=>by change P e (W (a,t₀))∈_;rw [hWP];exact hR a t₀ ht₀) hU₀ 1
  let w:C(J,ℂ):=⟨fun t=>W (1,t),W.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hAll(t:J):W (1,t)∈S (L.k e):=
    actual_low_lift_stays_between H L e w (fun t=>hW _) t₀ t hU₁ (fun v _=>by
      change P e (W (1,v))∈_;rw [hWP];exact hG1 v)
  let u:C(J,ℂ):=⟨fun t=>W (0,t),W.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨he,u,fun t=>hW _,fun t=>(hWP (0,t)).trans (congrArg Subtype.val (hG0 t)),⟨r,hr,?_⟩,⟨s,hs,?_⟩⟩
  · intro t ht
    exact actual_low_lift_stays_between H L e u (fun t=>hW _) t₀ t hU₀
      (fun v hv=>by change P e (W (0,v))∈_;rw [hWP];exact hR 0 v (hv.2.trans_lt (max_lt ht₀ ht)))
  · intro t ht
    let w':C(unitInterval,ℂ):=⟨fun a=>W (⟨1-(a:ℝ),sub_nonneg.2 a.property.2,sub_le_self _ a.property.1⟩,t),
      W.continuous.comp ((continuous_const.sub continuous_subtype_val).subtype_mk _ |>.prodMk continuous_const)⟩
    have h0:w' 0∈S (L.k e):=by simpa [w'] using hAll t
    have hu':w' 1∈S (L.k e):=
      L.stays e w' (fun a=>hW _) (fun a=>by unfold w';rw [ContinuousMap.coe_mk,hWP];exact hS _ t ht) h0 1
    simpa [u,w'] using hu'
end GeneralMultibrot.PrimitiveActualTrivialLowLift

end

section
/- Exact unbuilt source PrimitiveActualEventualLiftTest.lean SHA256 d529609a66201ad0285a3658b6bd29c5cd4107925520c06ac077fcacf9fd234a; original archived. -/
noncomputable section
open Set Filter Topology Complex Function
open scoped Classical unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.ActualPrimitiveMarkProperPath
open GeneralMultibrot.PrimitiveActualLowMiddleLift
open GeneralMultibrot.PrimitiveActualTrivialLowLift
open GeneralMultibrot.RouteArcCount
namespace GeneralMultibrot.PrimitiveActualEventualLiftTest
set_option maxHeartbeats 2000000

def cutLow (n:ℕ):J:=⟨1/((n:ℝ)+3),by positivity,by
  apply (div_lt_one (by positivity)).2; linarith [Nat.cast_nonneg (α:=ℝ) n]⟩
def cutHigh (n:ℕ):J:=⟨1-(cutLow n:ℝ),sub_pos.2 (cutLow n).property.2,
  sub_lt_self _ (cutLow n).property.1⟩

theorem eventual_cut_low_lt (r:ℝ)(hr:0<r):
    ∃n₀:ℕ,∀n≥n₀,(cutLow n:ℝ)<r:=by
  obtain ⟨n₀,hn₀⟩:=exists_nat_gt (1/r)
  refine ⟨n₀,fun n hn=>?_⟩
  change 1/((n:ℝ)+3)<r
  apply (div_lt_iff₀ (by positivity)).2
  have hn':(n₀:ℝ)≤n:=by exact_mod_cast hn
  have h1:1<r*((n:ℝ)+3):=by
    have he:1/r<(n:ℝ)+3:=by linarith
    nlinarith [(div_lt_iff₀ hr).1 he]
  exact h1

variable {ι:Type}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
variable (H:Sys Y N P h)(L:LowSystem H)(hY:IsOpen Y)
variable (e f:ι)(β:J→Y)(hβ:Continuous β)
variable (T:ℂ→ℂ)

def MiddleLow (n:ℕ):Prop:=
  ∃g:C(unitInterval,↥(S (h e))),
    (∀s:unitInterval,P e (g s).val=(β (between (cutLow n) (cutHigh n) s):ℂ))∧
    (g 0).val∈S (L.k e)∧T (g 1).val∈S (L.k f)

theorem actual_full_low_to_eventual (u:C(J,ℂ))
    (hu:∀t,u t∈S (h e))(hP:∀t,P e (u t)=(β t:ℂ))
    (hLo:∃r>0,∀t:J,(t:ℝ)<r→u t∈S (L.k e))
    (hHi:∃r>0,∀t:J,1-r<(t:ℝ)→T (u t)∈S (L.k f)):
    ∃n₀:ℕ,∀n≥n₀,MiddleLow H L e f β T n:=by
  obtain ⟨r,hr,hR⟩:=hLo
  obtain ⟨s,hs,hS⟩:=hHi
  obtain ⟨n₀,hn₀⟩:=eventual_cut_low_lt (min r s) (lt_min hr hs)
  refine ⟨n₀,fun n hn=>?_⟩
  let g:C(unitInterval,↥(S (h e))):=
    ⟨fun t=>⟨u (between (cutLow n) (cutHigh n) t),hu _⟩,
      (u.continuous.comp (between_cont _ _)).subtype_mk _⟩
  refine ⟨g,fun t=>hP _,?_,?_⟩
  · change u (between (cutLow n) (cutHigh n) 0)∈_
    rw [between_zero]
    exact hR _ ((hn₀ n hn).trans_le (min_le_left _ _))
  · change T (u (between (cutLow n) (cutHigh n) 1))∈_
    rw [between_one]
    exact hS _ (by change 1-s<1-(cutLow n:ℝ);linarith [(hn₀ n hn).trans_le (min_le_right _ _)])

variable (hTc:ContinuousOn T (S (h e)))(hTm:MapsTo T (S (h e)) (S (h f)))
variable (hTP:∀z∈S (h e),P f (T z)=P e z)
variable (hStart:∀ε>0,∃r>0,∀t:J,(t:ℝ)<r→(β t:ℂ)∈P e '' S ε)
variable (hFinish:∀ε>0,∃r>0,∀t:J,1-r<(t:ℝ)→(β t:ℂ)∈P f '' S ε)
include hY hβ hTc hTm hTP hStart hFinish in
theorem actual_eventual_to_full_low
    (hE:∃n₀:ℕ,∀n≥n₀,MiddleLow H L e f β T n):
    ∃u:C(J,ℂ),(∀t,u t∈S (h e))∧(∀t,P e (u t)=(β t:ℂ))∧
      (∀ε>0,∃r>0,∀t:J,(t:ℝ)<r→(u t).im<ε)∧
      (∀ε>0,∃r>0,∀t:J,1-r<(t:ℝ)→(T (u t)).im<ε):=by
  obtain ⟨r,hr,hR⟩:=hStart (L.k e) (L.pos e)
  obtain ⟨s,hs,hS⟩:=hFinish (L.k f) (L.pos f)
  obtain ⟨n₀,hn₀⟩:=eventual_cut_low_lt (min r s) (lt_min hr hs)
  obtain ⟨k,hk⟩:=hE
  let n:=max n₀ k
  have hn:=hn₀ n (le_max_left _ _)
  obtain ⟨g,hg,hg0,hg1⟩:=hk n (le_max_right _ _)
  have hL:∀t:J,(t:ℝ)≤cutLow n→β t∈O H L e:=fun t ht=>hR t (ht.trans_lt (hn.trans_le (min_le_left _ _)))
  have hH:∀t:J,(cutHigh n:ℝ)≤t→β t∈O H L f:=fun t ht=>hS t (by
    change 1-(cutLow n:ℝ)≤t at ht
    linarith [hn.trans_le (min_le_right _ _)])
  exact actual_full_low_lift_from_middle H L hY e f β hβ T hTc hTm hTP hStart hFinish
    (cutLow n) (cutHigh n) hL hH g hg hg0 hg1

variable (a:Arc P h)
variable (hS:∀ε>0,∃r>0,∀t:J,(t:ℝ)<r→(β t:ℂ)∈P a.e '' S ε)
variable (hF:∀ε>0,∃r>0,∀t:J,1-r<(t:ℝ)→(β t:ℂ)∈P a.f '' S ε)

include hY hβ hS hF in
/-- Exact selected canonical class recognition. The conclusion
produces a literal marked lift of the actual original path β. -/
theorem actual_marked_iff_eventual:
    (∃B:MarkedPath (Y:=Y) a,B.path=β)↔
      ∃n₀:ℕ,∀n≥n₀,MiddleLow H L a.e a.f β a.T n:=by
  constructor
  · rintro ⟨B,hB⟩
    have hLo:∃r>0,∀t:J,(t:ℝ)<r→B.lift t∈S (L.k a.e):=by
      obtain ⟨r,hr,hR⟩:=B.start (L.k a.e) (L.pos _)
      exact ⟨r,hr,fun t ht=>⟨(B.maps t).1,hR t ht⟩⟩
    have hHi:∃r>0,∀t:J,1-r<(t:ℝ)→a.T (B.lift t)∈S (L.k a.f):=by
      obtain ⟨r,hr,hR⟩:=B.finish (L.k a.f) (L.pos _)
      exact ⟨r,hr,fun t ht=>⟨(a.L.m (B.maps t)).1,hR t ht⟩⟩
    exact actual_full_low_to_eventual H L a.e a.f β a.T B.lift B.maps
      (fun t=>by rw [←hB];exact B.projects t) hLo hHi
  · intro hE
    obtain ⟨u,hu,hP,hSL,hTL⟩:=actual_eventual_to_full_low H L hY a.e a.f β hβ a.T
      a.L.d.continuousOn a.L.m a.L.c hS hF hE
    exact ⟨⟨β,u,hu,hP,hSL,hTL⟩,rfl⟩

variable (hCompact:∀C:Set Y,IsCompact C→∀i,(Subtype.val '' C)ᶜ∈N i)
include hY hβ hStart hFinish hCompact in
theorem actual_ptriv_iff_eventual:
    PTriv β↔e=f∧∃n₀:ℕ,∀n≥n₀,MiddleLow H L e e β id n:=by
  constructor
  · intro hTriv
    obtain ⟨r,hr,hR⟩:=hStart (L.k e) (L.pos e)
    obtain ⟨s,hs,hS⟩:=hFinish (L.k f) (L.pos f)
    obtain ⟨he,u,hu,hP,hLo,hHi⟩:=actual_trivial_has_both_low H L hY e f β ⟨r,hr,hR⟩ ⟨s,hs,hS⟩ hTriv
    exact ⟨he,actual_full_low_to_eventual H L e e β id u hu hP hLo hHi⟩
  · rintro ⟨he,hE⟩
    obtain ⟨u,hu,hP,hSL,hTL⟩:=actual_eventual_to_full_low H L hY e e β hβ id
      continuous_id.continuousOn (fun _ hz=>hz) (fun _ _=>rfl) hStart (he.symm ▸ hFinish) hE
    exact actual_both_low_trivial H e β u hu hP hSL hTL hCompact
end GeneralMultibrot.PrimitiveActualEventualLiftTest

end
