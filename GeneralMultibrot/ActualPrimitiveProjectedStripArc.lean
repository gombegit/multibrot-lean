/- Exact actual two-end projection of a nontrivial original canonical
path under any true regular physical covering. The two target ends
may coincide; this is NOT treated as trivial by definition.
The actual cover reflection of PTriv proves noncollapse. The two
global source-to-target strip lifts carry the same physical path,
with the exact square and uniformly low endpoint heights. -/
module
public import GeneralMultibrot.ActualPrimitiveProjectedStripNontrivial
public import GeneralMultibrot.ActualPrimitiveMarkProperPath
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function Metric
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.PrimitiveActualLowSystem GeneralMultibrot.PrimitiveCanonicalProperClass
open GeneralMultibrot.PrimitiveCanonicalProperNontrivial GeneralMultibrot.PrimitiveProperHomotopyTails
open GeneralMultibrot.ActualPrimitiveProjectedStripNontrivial GeneralMultibrot.ActualPrimitiveMarkProperPath
open GeneralMultibrot.RouteArcCount
namespace GeneralMultibrot.ActualPrimitiveProjectedStripArc
set_option maxHeartbeats 3500000
variable {ι κ:Type}{Y Z:Set ℂ}{N:ι→Filter ℂ}{M:κ→Filter ℂ}
variable {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
variable (H:Sys Y N P h)(K:Sys Z M Q k)
variable (a:Arc P h)(A:MarkedPath (Y:=Y) a)
variable (F:ℂ→ℂ)(Fm:MapsTo F Y Z)(hCov:IsCoveringMap Fm.restrict)
variable (e f:κ)(T U:ℂ→ℂ)
variable (Tm:MapsTo T (S (h a.e)) (S (k e)))(Um:MapsTo U (S (h a.f)) (S (k f)))
variable (Tc:ContinuousOn T (S (h a.e)))(Uc:ContinuousOn U (S (h a.f)))
variable (Tp:∀z∈S (h a.e),Q e (T z)=F (P a.e z))
variable (Up:∀z∈S (h a.f),Q f (U z)=F (P a.f z))
variable (Tlow:∀η>0,∃δ>0,∀z∈S (h a.e),z.im<δ→(T z).im<η)
variable (Ulow:∀η>0,∃δ>0,∀z∈S (h a.f),z.im<δ→(U z).im<η)
variable (hNon:¬PTriv A.path)(hComp:∀C:Set Z,IsCompact C→∀i,(Subtype.val ''C)ᶜ∈M i)
include H K hCov Tm Um Tc Uc Tp Up Tlow Ulow hNon hComp in
theorem actual_project_strip_arc:
    ∃b:Arc Q k,∃B:MarkedPath (Y:=Z) b,b.e=e∧b.f=f∧
      B.path=Fm.restrict∘A.path∧
      (∀z∈S (h a.e),b.T (T z)=U (a.T z))∧
      ∀t,B.lift t=T (A.lift t):=by
  let t₀:J:=⟨1/2,by norm_num,by norm_num⟩
  let z₀:=A.lift t₀
  have hz₀:z₀∈S (h a.e):=A.maps t₀
  have hBase:Q e (T z₀)=Q f (U (a.T z₀)):=by
    rw [Tp _ hz₀,Up _ (a.L.m hz₀),a.L.c _ hz₀]
  obtain ⟨V,W,L,hV⟩:=(K.af e).exists_lift (K.af f) (Tm hz₀) (Um (a.L.m hz₀)) hBase
  have hSquare:∀z∈S (h a.e),V (T z)=U (a.T z):=
    (K.af f).uniq (GeneralMultibrot.CanonicalStripAutomorphism.convex_S _).isPreconnected
      (L.d.continuousOn.comp Tc Tm) (Uc.comp a.L.d.continuousOn a.L.m)
      (L.m.comp Tm) (fun z hz=>by rw [L.c _ (Tm hz),Tp _ hz,Up _ (a.L.m hz),a.L.c _ hz])
      hz₀ hV
  let v:C(J,ℂ):=⟨T∘A.lift,Tc.comp_continuous A.lift.continuous A.maps⟩
  let β:=Fm.restrict∘A.path
  have hVmap(t:J):v t∈S (k e):=Tm (A.maps t)
  have hVproj(t:J):Q e (v t)=(β t:ℂ):=by
    change Q e (T (A.lift t))=F (A.path t)
    rw [Tp _ (A.maps t),A.projects]
  have hStart:∀η>0,∃δ>0,∀t:J,(t:ℝ)<δ→(v t).im<η:=by
    intro η hη
    obtain ⟨b,hb,hTb⟩:=Tlow η hη
    obtain ⟨δ,hδ,hA⟩:=A.start b hb
    exact ⟨δ,hδ,fun t ht=>hTb _ (A.maps t) (hA t ht)⟩
  have hFinish:∀η>0,∃δ>0,∀t:J,1-δ<(t:ℝ)→(V (v t)).im<η:=by
    intro η hη
    obtain ⟨b,hb,hUb⟩:=Ulow η hη
    obtain ⟨δ,hδ,hA⟩:=A.finish b hb
    refine ⟨δ,hδ,fun t ht=>?_⟩
    change (V (T (A.lift t))).im<η
    rw [hSquare _ (A.maps t)]
    exact hUb _ (a.L.m (A.maps t)) (hA t ht)
  rcases K.dich L with hn|⟨he,n,hDeck⟩
  · let b:Arc Q k:=⟨e,f,V,W,L,hn⟩
    exact ⟨b,⟨β,v,hVmap,hVproj,hStart,hFinish⟩,rfl,rfl,rfl,hSquare,fun _=>rfl⟩
  · subst f
    have hFinish':∀η>0,∃δ>0,∀t:J,1-δ<(t:ℝ)→(v t).im<η:=by
      intro η hη
      obtain ⟨δ,hδ,hD⟩:=hFinish η hη
      refine ⟨δ,hδ,fun t ht=>?_⟩
      simpa [hDeck _ (hVmap t)] using hD t ht
    have hT:=actual_both_low_trivial K e β v hVmap hVproj hStart hFinish' hComp
    have hc:Continuous A.path:=((H.af a.e).diff.continuousOn.comp_continuous A.lift.continuous A.maps).subtype_mk (fun t=>(H.af a.e).maps (A.maps t)) |>.congr
      (fun t=>Subtype.ext (A.projects t))
    exact False.elim (hNon (covering_reflects_ptriv hCov hc hT))
end GeneralMultibrot.ActualPrimitiveProjectedStripArc
#print axioms GeneralMultibrot.ActualPrimitiveProjectedStripArc.actual_project_strip_arc
