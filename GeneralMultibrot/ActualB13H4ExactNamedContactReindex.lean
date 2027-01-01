/- The named coherent double-sewn record prefix and native
physical original rings are different dependent indexings
of the same chart.  Preserve every ring function and the
completed physical spiral path through that exact indexing.
No new ordinary coordinate or deck choice. -/
module
public import GeneralMultibrot.ActualDLH4CompletedContactRawLabels
public import GeneralMultibrot.ActualB13H4NamedPrefixAfterRawDecision
public import GeneralMultibrot.RectangularTrimming
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalJointOpenLift
open GeneralMultibrot.FoliatedRectangleFlow (Bx)
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualDLDoubleSewnEmbedding GeneralMultibrot.ActualDLDoubleSewnPrefixSeed
open GeneralMultibrot.ActualDLDoubleSewnPriorRegistry GeneralMultibrot.ActualDLLaggedPhysicalRecord
open GeneralMultibrot.ActualDLRealAttachment GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.RectangularTrimming (smoothCurve)
open GeneralMultibrot.ParametricWidth (Curve)
namespace GeneralMultibrot.ActualDLDoubleSewnEmbedding
set_option autoImplicit false
set_option maxHeartbeats 4500000
local notation "Ipar"=>Ioo (0:ℝ) 1

def h4ReindexRing {U U' K K':Set ℂ}(hU:U=U')(hK:K=K')
    (A:RingCoordinates U K):RingCoordinates U' K':=by cases hU;cases hK;exact A
@[simp] theorem h4ReindexRing_h {U U' K K':Set ℂ}(hU:U=U')(hK:K=K')(A:RingCoordinates U K):
    (h4ReindexRing hU hK A).h=A.h:=by cases hU;cases hK;rfl
@[simp] theorem h4ReindexRing_P {U U' K K':Set ℂ}(hU:U=U')(hK:K=K')(A:RingCoordinates U K):
    (h4ReindexRing hU hK A).P=A.P:=by cases hU;cases hK;rfl
@[simp] theorem h4ReindexRing_theta {U U' K K':Set ℂ}(hU:U=U')(hK:K=K')(A:RingCoordinates U K):
    (h4ReindexRing hU hK A).theta=A.theta:=by cases hU;cases hK;rfl

def h4ReindexReflection {U U' K K':Set ℂ}(hU:U=U')(hK:K=K')(A:RingCoordinates U K)
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h):
    ReflectedOrdinaryEnd (h4ReindexRing hU hK A).theta (h4ReindexRing hU hK A).P (h4ReindexRing hU hK A).h:=by
  cases hU;cases hK;exact RA

def h4ReindexEndTransport {P P' Q Q' F F':ℂ→ℂ}{h h' k k':ℝ}
    (hP:P=P')(hQ:Q=Q')(hF:F=F')(hh:h=h')(hk:k=k')
    (E:EndTransport P Q F h k):EndTransport P' Q' F' h' k':=by
  cases hP;cases hQ;cases hF;cases hh;cases hk;exact E

@[simp] theorem h4ReindexEndTransport_T {P P' Q Q' F F':ℂ→ℂ}{h h' k k':ℝ}
    (hP:P=P')(hQ:Q=Q')(hF:F=F')(hh:h=h')(hk:k=k')(E:EndTransport P Q F h k):
    (h4ReindexEndTransport hP hQ hF hh hk E).T=E.T:=by
  cases hP;cases hQ;cases hF;cases hh;cases hk;rfl

@[simp] theorem h4ReindexEndTransport_k {P P' Q Q' F F':ℂ→ℂ}{h h' k k':ℝ}
    (hP:P=P')(hQ:Q=Q')(hF:F=F')(hh:h=h')(hk:k=k')(E:EndTransport P Q F h k):
    (h4ReindexEndTransport hP hQ hF hh hk E).k=E.k:=by
  cases hP;cases hQ;cases hF;cases hh;cases hk;rfl

/-- Uncast the genuinely identical completed measured prefix;
the raw-to-completed labels and entire old lift are retained. -/
theorem h4UnindexCompletedSpiral
    {U U' K K' T T':Set ℂ}(hU:U=U')(hK:K=K')(hT:T=T')
    (A:RingCoordinates U K)(RA:ReflectedOrdinaryEnd A.theta A.P A.h)
    (γ:Curve Ipar ℂ)
    (Z:SpiralCompletedPrefix (T:=T') (h4ReindexRing hU hK A) (h4ReindexReflection hU hK A RA) γ):
    ∃Z':SpiralCompletedPrefix (T:=T) A RA γ,Z'.x=Z.x∧Z'.y=Z.y∧Z'.g=Z.g∧Z'.Γ=Z.Γ:=by
  cases hU;cases hK;cases hT
  exact ⟨Z,rfl,rfl,rfl,rfl⟩

theorem actual_H4_named_completed_contacts_original_rings
    {Y K Y' B V L YT KT Bbase Ephys:Set ℂ}{R:FilledEnd Y K}{A₀:FilledEnd Y' B}
    (Pal:CoherentDoubleSewnPalette R A₀ V L)(T:FilledEnd YT KT)(I₀:NestedInclusion R T)
    {ι κ:Type*}{YS YC:Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys YS N P h)(HT:Sys YC N' Q k)(a:Arc P h)(b:Arc Q k){f:ℂ→ℂ}
    (C₁:MarkedCoverIso (P a.e) (Q b.e) f (h a.e) (k b.e))
    (M:MarkedFlower HT b){q:ℂ→ℂ}
    (Seed:PrefixSeed (r:=M.R.W-2) (q:=q) (B₀:=Bbase)
      (reindexFilled Pal.oldDomain Pal.oldCap R) T
      (reindexNestedInclusion Pal.oldDomain Pal.oldCap rfl rfl I₀) Pal.C)
    (qi:InjOn q (Bx (M.R.W-2)))(hBase:∀w∈Bx (M.R.W-2),q w=Q b.e (M.R.Φ (w+1)))
    {JIdx:Type*}
    (G:JIdx→SelectedLaggedPrefix (reindexFilled Pal.oldDomain Pal.oldCap R) T
      (reindexNestedInclusion Pal.oldDomain Pal.oldCap rfl rfl I₀) Pal.C Seed)
    (J:∀j,LiteralSecondPrefix (G j))
    (Mid:∀j,LiteralLaggedMiddle (N:=N) (YS:=YS) (v:=(G j).v) C₁ M (G j).s)
    (hPB:∀j,(G j).p∈B)(hBaseB:Bbase⊆B)(hBaseK':Bbase⊆KT)
    (hY'Dis:Disjoint YT KT)(hYT:YC⊆T.D\T.H ''Bbase)
    (hEB:Ephys⊆B)(hBaseE:Bbase⊆Ephys)(hBc:IsCompact Bbase)(hEc:IsCompact Ephys)
    (hStart:∀j,(G j).p∈Bbase)
    (hYS:YS⊆R.D\R.H ''Ephys)(hN:N a.e=𝓝ˢ (R.H ''Ephys))
    (Aold:RingCoordinates A₀.D (A₀.H ''Bbase))(Rold:ReflectedOrdinaryEnd Aold.theta Aold.P Aold.h)
    (Anew:RingCoordinates A₀.D (A₀.H ''Ephys))(Rnew:ReflectedOrdinaryEnd Anew.theta Anew.P Anew.h)
    {Vp Vp':Set ℂ}(Ao:RingCoordinates Vp Bbase)(Do:RingCoordinates Vp' Ephys)
    (Es:EndTransport Aold.P Ao.P A₀.Q Aold.h Ao.h)
    (Eg:EndTransport (Q b.e) Ao.P T.Q (k b.e) Ao.h)
    (Et:EndTransport Anew.P Do.P A₀.Q Anew.h Do.h)
    (Ep:EndTransport (P a.e) Do.P R.Q (h a.e) Do.h)
    {Jn Jg ℒ:ℂ→ℂ}(Jnd:DifferentiableOn ℂ Jn (S Anew.h))(Jnm:MapsTo Jn (S Anew.h) (S Aold.h))
    (Jne:∀z∈S Anew.h,Aold.P (Jn z)=Anew.P z)(Jnp:∀z∈S Anew.h,Jn (z+1)=Jn z+1)
    (hSq₀:∀z∈S (h a.e),Eg.T (Jg z)=ℒ (Ep.T z))
    (hSq₁:∀z∈S Anew.h,Es.T (Jn z)=ℒ (Et.T z))
    (hMidPin:∀j,∀r∈Ipar,Eg.T (Jg ((actualProperPath (Mid j).β).extend r))=
      Eg.T (M.R.Φ (linePt (G j).x ((G j).s+r*((Mid j).t-(G j).s))+1)))
    (uRaw xRaw ηRaw:JIdx→ℝ)(hRaw:∀j,M.lower (uRaw j)=(G j).x+1)
    (hRawX:∀j,Es.k (xRaw j)=Eg.k (uRaw j))
    (hRawη:∀j,Et.k (ηRaw j)=Ep.k ((Mid j).β.path 0).re)
    (hRegions:∀z∈(A₀.H ''Ephys)\(A₀.H ''Bbase),
      ∃D:PhysicalAttachment (A₀.H ''Ephys) (A₀.H ''Bbase) (A₀.D\A₀.H ''Bbase),z∈D.B):
    ∀j,Full G J j→
    ∃Z:SpiralCompletedPrefix (T:=A₀.H ''Ephys) Aold Rold
      (smoothCurve (Pal.emb.G∘(J j).L.g) (Pal.emb.Gd.continuousOn.comp (J j).L.gd.continuousOn (J j).L.gm)),
      ∃y∈Ephys,y∉Bbase∧(G j).v (G j).s=R.H y∧Aold.P (Z.g 1)=A₀.H y∧Z.g 1∈S Aold.h∧Z.x=xRaw j∧
      ∃g₁ ξ₁:ℝ→ℂ,ContinuousOn g₁ (Icc 0 1)∧g₁ 0=Z.g 1∧g₁ 0∈S Aold.h∧
        (∀t∈Ipar,ξ₁ t∈S Anew.h∧g₁ t=Jn (ξ₁ t))∧
        ContactWitness Aold.h Anew.h Jn Z.y (g₁ 0)∧Tendsto ξ₁ (𝓝[>] (0:ℝ)) (𝓝 (ηRaw j:ℂ)):=by
  intro j hj
  let A':=reindexFilled Pal.earlierDomain rfl A₀
  let R':=reindexFilled Pal.oldDomain Pal.oldCap R
  let I':=reindexNestedInclusion Pal.oldDomain Pal.oldCap rfl rfl I₀
  have hD:A₀.D=A'.D:=(reindexFilled_D _ _ _).symm
  have hB:A₀.H ''Bbase=A'.H ''Bbase:=by simp[A']
  have hE:A₀.H ''Ephys=A'.H ''Ephys:=by simp[A']
  let Aold':=h4ReindexRing hD hB Aold
  let Rold':=h4ReindexReflection hD hB Aold Rold
  let Anew':=h4ReindexRing hD hE Anew
  let Rnew':=h4ReindexReflection hD hE Anew Rnew
  let Es':EndTransport Aold'.P Ao.P A'.Q Aold'.h Ao.h:=
    h4ReindexEndTransport (by simp[Aold']) rfl (by simp[A']) (by simp[Aold']) rfl Es
  let Et':EndTransport Anew'.P Do.P A'.Q Anew'.h Do.h:=
    h4ReindexEndTransport (by simp[Anew']) rfl (by simp[A']) (by simp[Anew']) rfl Et
  let Ep':EndTransport (P a.e) Do.P R'.Q (h a.e) Do.h:=
    h4ReindexEndTransport rfl rfl (by simp[R']) rfl rfl Ep
  have esT:Es'.T=Es.T:=by simp [Es']
  have esk:Es'.k=Es.k:=by simp [Es']
  have etT:Et'.T=Et.T:=by simp [Et']
  have etk:Et'.k=Et.k:=by simp [Et']
  have epT:Ep'.T=Ep.T:=by simp [Ep']
  have epk:Ep'.k=Ep.k:=by simp [Ep']
  obtain ⟨Z,y,hy,hYoff,hV,hP,hZ,hX,g,ξ,gc,hg,hgS,hPair,hC,hLim⟩:=
    actual_H4_completed_contact_uses_raw_labels Pal.earlierSub R' T I' Pal.C A' Pal.emb
      HS HT a b C₁ M Seed qi hBase G J j (hPB j) hj (Mid j)
      hBaseB hBaseK' hY'Dis hYT hEB hBaseE hBc hEc (hStart j)
      (by simpa [R'] using hYS) (by simpa [R'] using hN)
      Aold' Rold' Anew' Rnew' Ao Do Es' Eg Et' Ep'
      (by simpa [Anew'] using Jnd) (by simpa [Aold',Anew'] using Jnm)
      (by simpa [Aold',Anew'] using Jne) (by simpa [Anew'] using Jnp)
      (by rw [epT];exact hSq₀) (by simpa [Anew',esT,etT] using hSq₁)
      (hMidPin j) (hRaw j) (by rw [esk];exact hRawX j) (by rw [etk,epk];exact hRawη j)
      (by rw [←hE, ←hB, ←hD]; exact hRegions)
  obtain ⟨Z',hx,hy',hg',hΓ'⟩:=h4UnindexCompletedSpiral hD hB hE Aold Rold _ Z
  refine ⟨Z',y,hy,hYoff,by simpa [R'] using hV,?_,?_,hx.trans hX,g,ξ,gc,?_,?_,?_,?_,hLim⟩
  · rw [hg'];simpa [Aold',A'] using hP
  · rw [hg'];simpa [Aold'] using hZ
  · rw [hg'];exact hg
  · simpa [Aold'] using hgS
  · simpa [Anew'] using hPair
  · rw [hy'];simpa [Aold',Anew'] using hC

end GeneralMultibrot.ActualDLDoubleSewnEmbedding
