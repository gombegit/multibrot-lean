/- A full selected actual source proper class comes from one literal
inverse sheet of the original source marked annular coordinate.
The sheet choice is made at a single genuinely low source seed; every
proper-class representative is lifted through that same sheet. No
factor equal to the global iterate degree is introduced in the
selected-class metric. -/
module
public import GeneralMultibrot.ActualPrimitiveSelectedClassFamilyLift
public import GeneralMultibrot.ActualPrimitiveUniformEndChain
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitiveProperClassEquiv
open GeneralMultibrot.ActualPrimitiveThinCollarHomeomorph GeneralMultibrot.ActualPrimitiveTrimmedMarking
open GeneralMultibrot.ActualPrimitiveTrimMarkedConverse GeneralMultibrot.ActualPrimitiveRadialJoint
open GeneralMultibrot.ActualPrimitiveTrimmedLiftMark GeneralMultibrot.ActualPrimitiveSelectedClassFamilyLift
open GeneralMultibrot.ActualPrimitiveOriginalEndModels
namespace GeneralMultibrot.ActualPrimitiveSelectedSourceImmersion
set_option maxHeartbeats 4500000
local notation "I"=>unitInterval
variable {p:ℕ}{U:Set ℂ}{K:Fin p→Set ℂ}
variable {Q:Option (Fin p)→ℂ→ℂ}{k:Option (Fin p)→ℝ}
local notation "Y₀"=>physicalDomain U K
variable (H:Sys (physicalDomain U K) (physicalF U K) Q k)(L:LowSystem H)
    (C:PhysicalHoles U K)(Ex:EndExhaustion (U:=U) (K:=K) Q k)
variable (r:Option (Fin p)→ℝ)(hr:∀e,0≤r e∧r e<L.k e/2)
    (hY:IsOpen (physicalDomain U K))(hC:∀B:Set ℂ,IsCompact B→B⊆physicalDomain U K→∀i,Bᶜ∈physicalF U K i)
variable {E:trimmed H L (fun _=>0)≃ₜtrimmed H L r}
    (hE:∀x,(E x:ℂ)=radialMap H L (fun _=>0) (fun e=>radialPush (r e) (L.k e/2)) x)
    (hEi:∀x,(E.symm x:ℂ)=radialMap H L r (fun e=>radialPull (r e) (L.k e/2)) x)
local notation "V"=>trimmed H L r

variable {X X₀ K₀:Set ℂ}{F:ℂ→ℂ}{e₀:ℕ}(hX₀:IsOpen X₀)(hsub:X⊆X₀)
    (q:X→trimmed H L r)(hq:IsProperMap q)(hqF:∀z:X,(q z:ℂ)=F z)
variable (b:Arc Q k)(A:EndModel X₀ K₀ (Q b.e) F (k b.e) e₀)

include C Ex hr hY hC hE hEi hX₀ hsub hq hqF in
/-- The literal source path and its entire true proper class have
holomorphic immersion and marked coordinates in the same fixed
selected inverse sheet.  The seed is a true original low source
point, available from a sufficiently fine actual contour. -/
theorem actual_selected_source_immersion (g:J→X)(hg:IsProperMap g)
    (B:MarkedPath (Y:=Y₀) b)(hB:B.path=pulledPath H L r (E:=E) (q∘g))
    (hSeed:∃δ>0,∀t:J,(t:ℝ)<δ→∃u∈S A.h,A.P u=(g t:ℂ)∧A.T u∈S (L.k b.e)):
    ∃G:ℂ→ℂ,DifferentiableOn ℂ G (S (k b.e))∧(∀z∈S (k b.e),deriv G z≠0)∧
      ∀g':J→X,PHom g g'→∃w:C(J,ℂ),(∀t,w t∈S (k b.e))∧
        (∀t,G (w t)=(g' t:ℂ))∧(∀ε>0,∃s>0,∀t:J,(t:ℝ)<s→(w t).im<r b.e+ε)∧
        ∀ε>0,∃s>0,∀t:J,1-s<(t:ℝ)→(b.T (w t)).im<r b.f+ε:=by
  let β:=q∘g
  have hβ:Continuous β:=hq.continuous.comp hg.continuous
  obtain ⟨D,hD,hDP,hD1⟩:=actual_reverse_motion_lift H L r hr hY hC hEi β hβ b.e B.lift B.maps
    (fun t=>by rw [←hB];exact B.projects t)
  let z:C(J,ℂ):=⟨fun t=>D (0,t),D.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hzM(t:J):z t∈S (k b.e):=hD (0,t)
  have hzP(t:J):Q b.e (z t)=(β t:ℂ):=(hDP (0,t)).trans ((actual_partial_pull_motion H L hY hC r hr).2.1 _)
  have hβconst:IsProperMap (β∘Prod.snd:I×J→V):=by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hβ.comp continuous_snd,fun C hC=>?_⟩
    have he:(β∘Prod.snd:I×J→V) ⁻¹' C=(univ:Set I)×ˢ(β ⁻¹' C):=by ext z;simp
    rw [he];exact isCompact_univ.prod ((hq.comp hg).isCompact_preimage hC)
  let W:C(I×J,ℂ):=⟨z∘Prod.snd,z.continuous.comp continuous_snd⟩
  obtain ⟨hLow,_⟩:=actual_marked_family_cutoffs H L C Ex r hr hY hC hE hEi b B (β∘Prod.snd) hβconst
    (fun t=>congrFun hB t) W (fun s=>hzM s.2) (fun s=>hzP s.2) D
    (fun s=>hD s) (fun s t=>hDP (s,t)) (fun t=>rfl) hD1
  obtain ⟨δ,hδ,hSd⟩:=hSeed
  have hε:0<L.k b.e-r b.e:=by linarith [(hr b.e).2,L.pos b.e]
  obtain ⟨a,ha,ha'⟩:=hLow (L.k b.e-r b.e) hε
  let t₀:J:=⟨min (min δ a) (1:ℝ)/2,by positivity,by have h:=min_le_right (min δ a) (1:ℝ);linarith⟩
  have htδ:(t₀:ℝ)<δ:=by change min (min δ a) 1/2<δ;linarith [(min_le_left (min δ a) (1:ℝ)).trans (min_le_left δ a)]
  have hta:(t₀:ℝ)<a:=by change min (min δ a) 1/2<a;linarith [(min_le_left (min δ a) (1:ℝ)).trans (min_le_right δ a)]
  obtain ⟨v,hv,hvP,hvT⟩:=hSd t₀ htδ
  have hzt:z t₀∈S (L.k b.e):=⟨(hzM t₀).1,by
    have hh:=ha' 0 t₀ hta
    change (z t₀).im<r b.e+(L.k b.e-r b.e) at hh;linarith⟩
  have hEq:Q b.e (z t₀)=Q b.e (A.T v):=by
    rw [hzP,A.maps v hv,hvP];exact hqF (g t₀)
  obtain ⟨j,hj⟩:=L.fibers b.e (z t₀) hzt (A.T v) hvT hEq
  let G:ℂ→ℂ:=fun w=>A.P (A.R (w+j))
  have hAdd(w:ℂ)(hw:w∈S (k b.e)):w+(j:ℂ)∈S (k b.e):=add_mem hw j
  have hR'(w:ℂ)(hw:w∈S (k b.e)):deriv A.R w≠0:=by
    have hRs:HasDerivAt A.R (deriv A.R w) w:=(A.Rd.differentiableAt ((isOpen_S _).mem_nhds hw)).hasDerivAt
    have hTs:HasDerivAt A.T (deriv A.T (A.R w)) (A.R w):=(A.Td.differentiableAt ((isOpen_S _).mem_nhds (A.Rm hw))).hasDerivAt
    have hId:HasDerivAt (A.T∘A.R) (1:ℂ) w:=(hasDerivAt_id w).congr_of_eventuallyEq
      ((show ∀ᶠ z:ℂ in 𝓝 w,z∈S (k b.e) from (isOpen_S _).mem_nhds hw).mono (fun z hz=>A.TR z hz))
    intro hn
    have he:deriv A.T (A.R w)*deriv A.R w=1:=(hTs.comp w hRs).unique hId
    rw [hn,mul_zero] at he;exact zero_ne_one he
  have hG:DifferentiableOn ℂ G (S (k b.e)):=A.af.diff.comp (A.Rd.comp ((differentiable_id.add_const (j:ℂ)).differentiableOn) hAdd) (fun w hw=>A.Rm (hAdd w hw))
  have hGn(w:ℂ)(hw:w∈S (k b.e)):deriv G w≠0:=by
    have hrD:HasDerivAt A.R (deriv A.R (w+j)) (w+j):=(A.Rd.differentiableAt ((isOpen_S _).mem_nhds (hAdd w hw))).hasDerivAt
    have hpD:HasDerivAt A.P (deriv A.P (A.R (w+j))) (A.R (w+j)):=(A.af.diff.differentiableAt ((isOpen_S _).mem_nhds (A.Rm (hAdd w hw)))).hasDerivAt
    have hDer:HasDerivAt G (deriv A.P (A.R (w+j))*(deriv A.R (w+j)*1)) w:=hpD.comp w (hrD.comp w ((hasDerivAt_id w).add_const (j:ℂ)))
    rw [hDer.deriv,mul_one]
    exact mul_ne_zero (A.af.deriv_ne _ (A.Rm (hAdd w hw))) (hR' _ (hAdd w hw))
  refine ⟨G,hG,hGn,?_⟩
  intro g' hHom
  obtain ⟨H',hHp,hH0,hH1⟩:=hHom
  let inc:X→X₀:=fun x=>⟨x,hsub x.property⟩
  have hInc:Continuous inc:=continuous_subtype_val.subtype_mk _
  let phys:C(I×J,X₀):=⟨inc∘H',hInc.comp hHp.continuous⟩
  letI:LocallyPathConnectedSpace I:=(convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  letI:ContractibleSpace I:=(convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by norm_num,by norm_num⟩
  letI:LocallyPathConnectedSpace J:=(convex_Ioo (0:ℝ) 1).locallyPathConnectedSpace
  letI:ContractibleSpace J:=(convex_Ioo (0:ℝ) 1).contractibleSpace ⟨t₀.val,t₀.property⟩
  obtain ⟨U',⟨hU0,hUP⟩,_⟩:=A.af.actual_cover hX₀ |>.existsUnique_continuousMap_lifts phys (0,t₀) ⟨v,hv⟩
    (Subtype.ext (by change A.P v=(H' (0,t₀):ℂ);rw [hH0];exact hvP))
  let z':C(I×J,ℂ):=⟨fun s=>U' s,U'.continuous.subtype_val⟩
  have hz'M(s:I×J):z' s∈S A.h:=(U' s).2
  have hz'P(s:I×J):A.P (z' s)=(H' s:ℂ):=congrArg Subtype.val (congrFun hUP s)
  let W':C(I×J,ℂ):=⟨fun s=>A.T (z' s)-(j:ℂ),(A.Td.continuousOn.comp_continuous z'.continuous hz'M).sub continuous_const⟩
  have hW'M(s:I×J):W' s∈S (k b.e):=by
    have h:=A.Tm (hz'M s)
    exact ⟨by simpa [W'] using h.1,by simpa [W'] using h.2⟩
  let β':I×J→V:=q∘H'
  have hβ':IsProperMap β':=hq.comp hHp
  have hWP(s:I×J):Q b.e (W' s)=(β' s:ℂ):=by
    have hShift:W' s+(j:ℂ)=A.T (z' s):=by change A.T (z' s)-j+j=A.T (z' s);ring
    rw [←(H.af b.e).per (hW'M s) j,hShift,A.maps _ (hz'M s),hz'P]
    exact (hqF (H' s)).symm
  have hPin:W' (0,t₀)=z t₀:=by
    have hh:z' (0,t₀)=v:=congrArg Subtype.val hU0
    change A.T (z' (0,t₀))-j=z t₀
    rw [hh,hj];ring
  have hInit(t:J):W' (0,t)=z t:=by
    refine (H.af b.e).uniq (isPreconnected_univ:IsPreconnected (univ:Set J))
      (W'.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn z.continuous.continuousOn
      (fun t _=>hW'M (0,t)) (fun t _=>?_) (mem_univ t₀) hPin t trivial
    change Q b.e (W' (0,t))=Q b.e (z t)
    rw [hWP,hzP]
    change (q (H' (0,t)):ℂ)=(q (g t):ℂ)
    rw [hH0]
  have hInitial(t:J):β' (0,t)=β t:=by change q (H' (0,t))=q (g t);rw [hH0]
  have hEnd(t:J):β' (1,t)=q (g' t):=by change q (H' (1,t))=q (g' t);rw [hH1]
  obtain ⟨hLo,hHi⟩:=actual_marked_family_cutoffs H L C Ex r hr hY hC hE hEi b B β' hβ'
    (fun t=>by rw [hB];apply Subtype.ext;change (E.symm (β t):ℂ)=(E.symm (β' (0,t)):ℂ);rw [hInitial]) W' hW'M hWP D
    (fun t=>hD t) (fun s t=>by rw [hDP];change radialMap H L r (partialPull H L r s) (β t)=radialMap H L r (partialPull H L r s) (β' (0,t));rw [hInitial])
    (fun t=>show z t=W' (0,t) from (hInit t).symm) hD1
  let w:C(J,ℂ):=⟨fun t=>W' (1,t),W'.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨w,fun t=>hW'M (1,t),?_,?_,?_⟩
  · intro t
    have hh:W' (1,t)+(j:ℂ)=A.T (z' (1,t)):=by change A.T (z' (1,t))-j+j=A.T (z' (1,t));ring
    change A.P (A.R (W' (1,t)+j))=(g' t:ℂ)
    rw [hh,A.RT _ (hz'M _),hz'P,hH1]
  · intro ε hε;obtain ⟨δ,hδ,hD⟩:=hLo ε hε;exact ⟨δ,hδ,fun t ht=>hD 1 t ht⟩
  · intro ε hε;obtain ⟨δ,hδ,hD⟩:=hHi ε hε;exact ⟨δ,hδ,fun t ht=>hD 1 t ht⟩
end GeneralMultibrot.ActualPrimitiveSelectedSourceImmersion
