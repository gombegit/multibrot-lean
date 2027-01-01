/- The actual finite trim preserves canonical marked cutoffs through
a *whole proper homotopy class*, not merely for a chosen representative.
Lift the simultaneous partial radial trim over the physical class
homotopy, compare its untrimmed end with the genuine marked homotopy
lift in arbitrarily small true collars, and reverse the same radial
coordinate at both end lifts. This is the core of the selected
SOURCE-class physical metric (rather than a full degree pullback). -/
module
public import GeneralMultibrot.ActualPrimitiveRetainedAssemblyRecovery
public import GeneralMultibrot.ActualPrimitiveAlignedMetricChain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph
open GeneralMultibrot.ActualPrimitiveTrimmedMarking GeneralMultibrot.ActualPrimitiveRadialJoint
open GeneralMultibrot.ActualPrimitiveTrimmedLiftMark GeneralMultibrot.ActualPrimitiveTrimMarkedConverse
open GeneralMultibrot.ActualPrimitiveThinSystem GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
namespace GeneralMultibrot.ActualPrimitiveSelectedClassFamilyLift
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000
local notation "I"=>unitInterval
variable {ι:Type}[Fintype ι]{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h)(L:LowSystem H)(a:ι→ℝ)(ha:∀e,0≤a e∧a e<L.k e/2)
variable (hY:IsOpen Y)(hCompact:∀C:Set ℂ,IsCompact C→C⊆Y→∀i,Cᶜ∈N i)

include ha hY hCompact in
/-- A whole continuous family of raw paths lifts simultaneously
through the actual inverse-trim motion, with its *entire* initial
family pinned by genuine covering uniqueness. -/
theorem actual_partial_motion_family_lift {Z:Type}[TopologicalSpace Z][ContractibleSpace Z][LocallyPathConnectedSpace Z]
    (z₀:Z)(β:Z→trimmed H L a)(hβ:Continuous β)(e:ι)(w:C(Z,ℂ))
    (hw:∀t,w t∈S (h e))(hProj:∀t,P e (w t)=(β t:ℂ)):
    ∃U:C(I×Z,ℂ),(∀q,U q∈S (h e))∧
      (∀q,P e (U q)=radialMap H L a (partialPull H L a q.1) (β q.2))∧∀t,U (0,t)=w t:=by
  let f:I×Z→Y:=fun v=>⟨radialMap H L a (partialPull H L a v.1) (β v.2),
    (radialMap_mem H L (fun i=>(ha i).1) (fun _=>le_rfl) (partialPull_maps H L a ha v.1) (β v.2)).1⟩
  have hf:Continuous f:=((actual_partial_pull_motion H L hY hCompact a ha).1.comp (continuous_fst.prodMk (hβ.comp continuous_snd))).subtype_mk _
  have hf0(t:Z):(f (0,t):ℂ)=(β t:ℂ):=(actual_partial_pull_motion H L hY hCompact a ha).2.1 _
  let F:C(I×Z,Y):=⟨f,hf⟩
  letI:ContractibleSpace I:=(convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by norm_num,by norm_num⟩
  letI:LocallyPathConnectedSpace I:=(convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  obtain ⟨G,⟨hG0,hG⟩,_⟩:=(H.af e).actual_cover hY |>.existsUnique_continuousMap_lifts F (0,z₀) ⟨w z₀,hw z₀⟩
    (Subtype.ext ((hProj z₀).trans (hf0 z₀).symm))
  let U:C(I×Z,ℂ):=⟨fun q=>G q,G.continuous.subtype_val⟩
  have hU(q:I×Z):U q∈S (h e):=(G q).2
  have hUp(q:I×Z):P e (U q)=(f q:ℂ):=congrArg Subtype.val (congrFun hG q)
  have hUE(t:Z):U (0,t)=w t:=by
    refine (H.af e).uniq (isPreconnected_univ:IsPreconnected (univ:Set Z))
      (U.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn w.continuous.continuousOn
      (fun t _=>hU (0,t)) (fun t _=>by change P e (U (0,t))=P e (w t);rw [hUp,hf0,hProj]) (mem_univ z₀) (congrArg Subtype.val hG0) t trivial
  exact ⟨U,hU,hUp,hUE⟩

variable {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
variable {Q:Option (Fin p)→ℂ→ℂ}{k:Option (Fin p)→ℝ}
local notation "Y₀"=>physicalDomain U K
variable (H₀:Sys (physicalDomain U K) (physicalF U K) Q k)(L₀:LowSystem H₀)
    (C:PhysicalHoles U K)(Ex:EndExhaustion (U:=U) (K:=K) Q k)
variable (r:Option (Fin p)→ℝ)(hr:∀e,0≤r e∧r e<L₀.k e/2)
    (hY₀:IsOpen (physicalDomain U K))(hC:∀C:Set ℂ,IsCompact C→C⊆physicalDomain U K→∀i,Cᶜ∈physicalF U K i)
variable {E:trimmed H₀ L₀ (fun _=>0)≃ₜtrimmed H₀ L₀ r}
    (hE:∀x,(E x:ℂ)=radialMap H₀ L₀ (fun _=>0) (fun e=>radialPush (r e) (L₀.k e/2)) x)
    (hEi:∀x,(E.symm x:ℂ)=radialMap H₀ L₀ r (fun e=>radialPull (r e) (L₀.k e/2)) x)
local notation "V"=>trimmed H₀ L₀ r

include H₀ L₀ C Ex hY₀ in
/-- A literal original physical path in one selected proper class
retains the same chosen canonical marked lift. Arbitrarily small
actual collars give genuinely vanishing end heights (both), not
just a fixed-neighborhood bound. -/
theorem actual_marked_path_in_class (b:Arc Q k)(B:MarkedPath (Y:=Y₀) b)
    (f:J→Y₀)(hF:PHom B.path f):∃B':MarkedPath (Y:=Y₀) b,B'.path=f:=by
  obtain ⟨F,hF,hF0,hF1⟩:=hF
  obtain ⟨G,hG,hGP,hG0,_,_⟩:=marked_homotopy_lift H₀ L₀ hY₀ B hF hF0
  let t₀:J:=⟨1/2,by norm_num,by norm_num⟩
  letI:ContractibleSpace I:=(convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by norm_num,by norm_num⟩
  letI:ContractibleSpace J:=(convex_Ioo (0:ℝ) 1).contractibleSpace ⟨t₀.val,t₀.property⟩
  let l:C(J,ℂ):=⟨fun t=>G (1,t),G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hUni(ε:ℝ)(hε:0<ε):
      (∃s>0,∀t:J,(t:ℝ)<s→(l t).im<ε)∧
      ∃s>0,∀t:J,1-s<(t:ℝ)→(b.T (l t)).im<ε:=by
    obtain ⟨L',hL'⟩:=actual_low_system_below C H₀ Ex (fun _=>ε) (fun _=>hε)
    obtain ⟨F',hFm,hFp,hF0',⟨δ,hδ,hLow⟩,⟨δ',hδ',hHigh⟩⟩:=marked_homotopy_lift H₀ L' hY₀ B hF hF0
    have he(q:I×J):G q=F' q:=(H₀.af b.e).uniq (isPreconnected_univ:IsPreconnected (univ:Set (I×J)))
      G.continuous.continuousOn F'.continuous.continuousOn
      (fun q _=>hG q.1 q.2) (fun q _=>(hGP q.1 q.2).trans (hFp q.1 q.2).symm)
      (mem_univ (0,t₀)) ((hG0 t₀).trans (hF0' t₀).symm) q trivial
    refine ⟨⟨δ,hδ,fun t ht=>?_⟩,⟨δ',hδ',fun t ht=>?_⟩⟩
    · change (G (1,t)).im<ε;rw [he];exact (hLow 1 t ht).2.trans (hL' _)
    · change (b.T (G (1,t))).im<ε;rw [he];exact (hHigh 1 t ht).2.trans (hL' _)
  refine ⟨⟨f,l,fun t=>hG 1 t,fun t=>by change Q b.e (G (1,t))=(f t:ℂ);rw [hGP,hF1],
    fun ε hε=>(hUni ε hε).1,fun ε hε=>(hUni ε hε).2⟩,rfl⟩

include hE hEi hY₀ hC hr in
/-- The raw height excess is bounded by the untrimmed height,
for any one genuine reverse-trim path and its chosen endpoint. -/
theorem actual_reverse_height_bound (β:J→V)(e:Option (Fin p))(t:J)(u:C(I,ℂ))
    (hu:∀s,u s∈S (k e))(hProj:∀s,Q e (u s)=(partialMotion H₀ L₀ r hr β (s,t):ℂ))
    {ε:ℝ}(hSmall:(u 1).im<min ε (L₀.k e/2)):(u 0).im<r e+ε:=by
  have hz:(u 1).im<L₀.k e/2:=hSmall.trans_le (min_le_right _ _)
  rw [actual_reverse_low_coordinate H₀ L₀ r hr hY₀ hC hE hEi β e t u hu hProj hz,
    radialLift_im,radialPush_low (half_pos (L₀.pos e)) hz.le]
  have hp:(L₀.k e/2-r e)/(L₀.k e/2)≤1:=(div_le_one (half_pos (L₀.pos e))).2 (by linarith [(hr e).1])
  have hmul:=(mul_le_of_le_one_left (hu 1).1.le hp).trans_lt (hSmall.trans_le (min_le_left _ _))
  linarith

include C Ex hY₀ in
/-- Exact untrimmed low ends of one continuous physical homotopy
family: the chosen lift is pinned by the original marked central
slice, then compared to actual smaller collars. -/
theorem actual_untrimmed_marked_family (b:Arc Q k)(B:MarkedPath (Y:=Y₀) b)
    (β:I×J→V)(hβ:IsProperMap β)
    (hB:∀t,B.path t=pulledPath H₀ L₀ r (E:=E) (fun u=>β (0,u)) t)
    (W:C(I×J,ℂ))(hW:∀q,W q∈S (k b.e))
    (hWP:∀q,Q b.e (W q)=(E.symm (β q):ℂ))
    (hWInit:∀t,W (0,t)=B.lift t):
    (∀ε>0,∃s>0,∀u:I,∀t:J,(t:ℝ)<s→(W (u,t)).im<min ε (L₀.k b.e/2))∧
      ∀ε>0,∃s>0,∀u:I,∀t:J,1-s<(t:ℝ)→(b.T (W (u,t))).im<min ε (L₀.k b.f/2):=by
  let t₀:J:=⟨1/2,by norm_num,by norm_num⟩
  letI:ContractibleSpace I:=(convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by norm_num,by norm_num⟩
  letI:ContractibleSpace J:=(convex_Ioo (0:ℝ) 1).contractibleSpace ⟨t₀.val,t₀.property⟩
  let hZero:trimmed H₀ L₀ (fun _=>0)=Y₀:=by ext z;exact ⟨fun hz=>hz.1,fun hz=>⟨hz,fun _ _ hw _=>hw.1⟩⟩
  let A:V≃ₜY₀:=E.symm.trans (Homeomorph.setCongr hZero)
  let f:I×J→Y₀:=A∘β
  have hf:IsProperMap f:=A.isProperMap.comp hβ
  have hf0(t:J):f (0,t)=B.path t:=(Subtype.ext rfl).trans (hB t).symm
  have hUni(ε:ℝ)(hε:0<ε):
      (∃s>0,∀u:I,∀t:J,(t:ℝ)<s→(W (u,t)).im<min ε (L₀.k b.e/2))∧
      ∃s>0,∀u:I,∀t:J,1-s<(t:ℝ)→(b.T (W (u,t))).im<min ε (L₀.k b.f/2):=by
    obtain ⟨L',hL'⟩:=actual_low_system_below C H₀ Ex (fun e=>min ε (L₀.k e/2)) (fun e=>lt_min hε (half_pos (L₀.pos e)))
    obtain ⟨F,hFm,hFp,hF0,⟨δ,hδ,hLow⟩,⟨δ',hδ',hHigh⟩⟩:=marked_homotopy_lift H₀ L' hY₀ B hf hf0
    have he(q:I×J):W q=F q:=(H₀.af b.e).uniq (isPreconnected_univ:IsPreconnected (univ:Set (I×J)))
      W.continuous.continuousOn F.continuous.continuousOn
      (fun q _=>hW q) (fun q _=>(hWP q).trans (hFp q.1 q.2).symm)
      (mem_univ (0,t₀)) ((hWInit t₀).trans (hF0 t₀).symm) q trivial
    refine ⟨⟨δ,hδ,fun u t ht=>?_⟩,⟨δ',hδ',fun u t ht=>?_⟩⟩
    · rw [he];exact (hLow u t ht).2.trans (hL' _)
    · rw [he];exact (hHigh u t ht).2.trans (hL' _)
  exact ⟨fun ε hε=>(hUni ε hε).1,fun ε hε=>(hUni ε hε).2⟩

include C Ex hE hEi hY₀ hC in
/-- Every raw lift in one genuine proper physical class homotopy
has the same selected canonical start/far cutoff coordinates, provided
its initial entire lift is the reverse motion of the chosen marked
representative. Uniform over the homotopy parameter; no boundary LC. -/
theorem actual_marked_family_cutoffs (b:Arc Q k)(B:MarkedPath (Y:=Y₀) b)
    (β:I×J→V)(hβ:IsProperMap β)
    (hB:∀t,B.path t=pulledPath H₀ L₀ r (E:=E) (fun u=>β (0,u)) t)
    (W₀:C(I×J,ℂ))(hW₀:∀q,W₀ q∈S (k b.e))
    (hWP:∀q,Q b.e (W₀ q)=(β q:ℂ))
    (U₀:C(I×J,ℂ))(hU₀:∀q,U₀ q∈S (k b.e))
    (hUP₀:∀s t,Q b.e (U₀ (s,t))=(partialMotion H₀ L₀ r hr (fun u=>β (0,u)) (s,t):ℂ))
    (hUStart:∀t,U₀ (0,t)=W₀ (0,t))(hUFinish:∀t,U₀ (1,t)=B.lift t):
    (∀ε>0,∃s>0,∀u:I,∀t:J,(t:ℝ)<s→(W₀ (u,t)).im<r b.e+ε)∧
      ∀ε>0,∃s>0,∀u:I,∀t:J,1-s<(t:ℝ)→(b.T (W₀ (u,t))).im<r b.f+ε:=by
  let t₀:J:=⟨1/2,by norm_num,by norm_num⟩
  letI:ContractibleSpace I:=(convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by norm_num,by norm_num⟩
  letI:LocallyPathConnectedSpace I:=(convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  letI:ContractibleSpace J:=(convex_Ioo (0:ℝ) 1).contractibleSpace ⟨t₀.val,t₀.property⟩
  letI:LocallyPathConnectedSpace J:=(convex_Ioo (0:ℝ) 1).locallyPathConnectedSpace
  obtain ⟨G,hG,hGP,hG0⟩:=actual_partial_motion_family_lift H₀ L₀ r hr hY₀ hC (0,t₀) β hβ.continuous b.e W₀ hW₀ hWP
  have hInitial(s:I)(t:J):G (s,(0,t))=U₀ (s,t):=by
    refine (H₀.af b.e).uniq (isPreconnected_univ:IsPreconnected (univ:Set I))
      (G.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      (U₀.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun s _=>hG (s,(0,t))) (fun s _=>?_)
      (mem_univ (0:I)) ((hG0 (0,t)).trans (hUStart t).symm) s trivial
    change Q b.e (G (s,(0,t)))=Q b.e (U₀ (s,t))
    exact (hGP (s,(0,t))).trans (hUP₀ s t).symm
  let W:C(I×J,ℂ):=⟨fun q=>G (1,q),G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hGP1(q:I×J):Q b.e (W q)=(E.symm (β q):ℂ):=by
    change Q b.e (G (1,q))=(E.symm (β q):ℂ)
    rw [hGP,(actual_partial_pull_motion H₀ L₀ hY₀ hC r hr).2.2,hEi]
  have hStart(t:J):W (0,t)=B.lift t:=(hInitial 1 t).trans (hUFinish t)
  obtain ⟨hLo,hHi⟩:=actual_untrimmed_marked_family H₀ L₀ C Ex r hY₀ b B β hβ hB W (fun q=>hG (1,q)) hGP1 hStart
  constructor
  · intro ε hε
    obtain ⟨s,hs,hS⟩:=hLo ε hε
    refine ⟨s,hs,fun u t ht=>?_⟩
    let Z:C(I,ℂ):=⟨fun s=>G (s,(u,t)),G.continuous.comp (continuous_id.prodMk continuous_const)⟩
    have hZP(s:I):Q b.e (Z s)=(partialMotion H₀ L₀ r hr (fun z=>β (u,z)) (s,t):ℂ):=hGP (s,(u,t))
    have hSmall:(Z 1).im<min ε (L₀.k b.e/2):=hS u t ht
    have he:=actual_reverse_height_bound H₀ L₀ r hr hY₀ hC hE hEi (fun z=>β (u,z)) b.e t Z (fun s=>hG (s,(u,t))) hZP hSmall
    change (G (0,(u,t))).im<r b.e+ε at he
    simpa only [hG0] using he
  · intro ε hε
    obtain ⟨s,hs,hS⟩:=hHi ε hε
    refine ⟨s,hs,fun u t ht=>?_⟩
    let Z:C(I,ℂ):=⟨fun s=>b.T (G (s,(u,t))),b.L.d.continuousOn.comp_continuous
      (G.continuous.comp (continuous_id.prodMk continuous_const)) (fun s=>hG (s,(u,t)))⟩
    have hZP(s:I):Q b.f (Z s)=(partialMotion H₀ L₀ r hr (fun z=>β (u,z)) (s,t):ℂ):=
      (b.L.c _ (hG (s,(u,t)))).trans (hGP (s,(u,t)))
    have hSmall:(Z 1).im<min ε (L₀.k b.f/2):=hS u t ht
    have he:=actual_reverse_height_bound H₀ L₀ r hr hY₀ hC hE hEi (fun z=>β (u,z)) b.f t Z (fun s=>b.L.m (hG (s,(u,t)))) hZP hSmall
    change (b.T (G (0,(u,t)))).im<r b.f+ε at he
    simpa only [hG0] using he

end GeneralMultibrot.ActualPrimitiveSelectedClassFamilyLift
