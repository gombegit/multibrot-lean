/- Degree-general, zero-based access version of the actual
B13/B14 Side and Cmp interfaces. Index k denotes the literal
criticalOrbit(k+1); physical residue uses k mod p, so the
reference one-based cyclic convention is shifted uniformly.
Every metric condition and based universal path bound is kept.
The only semantic change is to split the true literal forward
family E from the separate metric reference family Eaux.
Neither Eaux_step nor Eaux=E is asserted. -/
module
public import GeneralMultibrot.ActualB13PhysicalOmegaStep
public import GeneralMultibrot.ActualB13TrueForwardAccessFromRayPt
public import GeneralMultibrot.ActualB10BoundedPathClass
public import GeneralMultibrot.ActualB13UniformPhysicalPatchCompact
public import GeneralMultibrot.UnboundedMotionLiftCompare
@[expose] public section
noncomputable section
open Set Function Topology Complex Metric
open GeneralMultibrot GeneralMultibrot.ActualB13LandedPathClass
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.UnboundedDiskMetric
open GeneralMultibrot.UnboundedCuspTheory GeneralMultibrot.UnboundedMotionLiftCompare
namespace GeneralMultibrot.ActualNormalizedFilledEnd
local notation "I₁"=>Icc (0:ℝ) 1
local notation "𝔻"=>ball (0:ℂ) 1
set_option maxHeartbeats 2600000

def ActualSideQC (F:ℂ≃ₜℂ):Prop:=
  (∃β:NoWanderingDomains.BeltramiCoeff,NoWanderingDomains.IsQCAnalytic F β)∧
    NoWanderingDomains.SensePreserving F

def actualSideStart {d:ℕ}(hd:2≤d)(c:ℂ)(δ:ℝ)(k:ℕ):ℂ:=
  directPhysicalStrip hd c ((d:ℝ)^k*δ,0)

def actualSideParent (p:ℕ→ℕ)(l j k:ℕ):ℕ:=k%p (l*j+1)

def actualSideHigh {d:ℕ}(hd:2≤d)(c:ℂ)(δ:ℝ)(p:ℕ→ℕ)(l j k:ℕ):ℝ→ℂ:=
  actualDirectHighAccessBridge hd c 0 0 ((d:ℝ)^k*δ)
    ((d:ℝ)^(actualSideParent p l j k)*δ)

def actualSideMark (d:ℕ)(c:ℂ)(k:ℕ):ℂ:=criticalOrbit d c (k+1)

def actualSideChartChildPiece (p:ℕ→ℕ)(l:ℕ)(χ:ℕ→ℕ→ℂ≃ₜℂ)(r Λ:ℝ)
    (j i:ℕ):Set ℂ:=
  {z|Λ*‖χ j i z‖<r∧∀i'<p (l*(j+1)),i'%p (l*j)=i→1/r<‖χ (j+1) i' z‖}

def actualSideChartLastPiece (d:ℕ)(c:ℂ)(p:ℕ→ℕ)(l:ℕ)(χ:ℕ→ℕ→ℂ≃ₜℂ)
    (ρ:ℕ→ℕ→ℝ)(r Λ:ℝ)(j i:ℕ):Set ℂ:=
  {z|Λ*‖χ j i z‖<r∧∀k<p (l*j+1),k%p (l*j)=i→ρ j k/r<‖z-actualSideMark d c k‖}

/-- A single actual universal cover based at the common outer
mark; all paths have genuine continuous disk lifts there. -/
def ActualSideBdd (O:Set ℂ)(a:ℂ)(C:ℝ)(I:Set ℕ)(g:ℕ→ℝ→ℂ):Prop:=
  ∃P:ℂ→ℂ,Univ O P∧P 0=a∧∀k∈I,∃u:ℝ→ℂ,
    FullPath 𝔻 0 (u 1) u∧EqOn (P∘u) (g k) I₁∧dd 0 (u 1)≤C

theorem actual_side_bdd_from_bp
    {O:Set ℂ}{a:ℂ}{C:ℝ}{I:Set ℕ}{g:ℕ→ℝ→ℂ}
    (hO:IsOpen O){P:ℂ→ℂ}(hP:Univ O P)(hP0:P 0=a)
    (hStart:∀k∈I,g k 0=a)
    (hBp:∀k∈I,ActualB10BoundedPathClass.Bp O C (g k)):
    ActualSideBdd O a C I g:=by
  refine ⟨P,hP,hP0,?_⟩
  intro k hk
  let b:=hBp k hk
  obtain ⟨u,huc,hum,huP,hu0⟩:=actual_lift_convex hP hO (convex_Icc (0:ℝ) 1)
    b.1 b.2.1 zI (mem_ball_self one_pos) (hP0.trans (hStart k hk).symm)
  have hl:ActualB10BoundedPathClass.LiftPath P (g k) u:=⟨huc,hum,huP⟩
  have hL:=b.2.2 P hP u hl
  exact ⟨u,⟨huc,hum,hu0,rfl⟩,huP,by simpa only[hu0] using hL⟩

/-- The actual common combinatorics. High starts and parents
are explicit functions above, not independently chosen paths. -/
structure ActualSideCombinatorics (p:ℕ→ℕ)(l b:ℕ)(δ:ℝ):Prop where
  stride:1≤l
  root:0<p 0
  mono:StrictMono p
  dvd:∀n,p n∣p (n+1)
  bounded:∀n,p (n+1)≤b*p n
  δpos:0<δ
  parent:∀j k,k<p (l*(j+1)+1)→actualSideParent p l j k<p (l*j+1)∧
    actualSideParent p l j k%p (l*j)=k%p (l*j)

/-- All genuine physical metric parts and actual universal
bounds. These are NOT consequences of path homotopy alone. -/
structure ActualSideMetrics {d:ℕ}(hd:2≤d)(c:ℂ)(p:ℕ→ℕ)(l:ℕ)
    (r Λ R C δ:ℝ) where
  χ:ℕ→ℕ→ℂ≃ₜℂ
  ρ:ℕ→ℕ→ℝ
  τ:ℕ→ℕ→ℝ→ℂ
  σ:ℕ→ℕ→ℝ→ℂ
  qc:∀j i,i<p (l*j)→ActualSideQC (χ j i)
  hol:∀j i,i<p (l*j)→DifferentiableOn ℂ (χ j i) {z|1/r<Λ*‖χ j i z‖∧‖χ j i z‖<r}
  zero:∀j i,i<p (l*j)→χ j i (actualSideMark d c i)=0
  sib:∀j i,i<p (l*j)→∀i',i'<p (l*j)→i≠i'→∀z,‖χ j i z‖<r → r ≤ ‖χ j i' z‖
  nest:∀j i,i<p (l*(j+1))→∀z,‖χ (j+1) i z‖<r → Λ*‖χ j (i%p (l*j)) z‖≤1/r
  orb:∀j k,Λ*‖χ j (k%p (l*j)) (actualSideMark d c k)‖≤1/r
  root:∀i<p 0,∀z,‖χ 0 i z‖<r→ greenPotential d c z<δ
  ρ_pos:∀j k,k<p (l*j+1)→0<ρ j k
  ρ_sib:∀j k,k<p (l*j+1)→∀k',k'<p (l*j+1)→k≠k'→∀z,
    ‖z-actualSideMark d c k‖<r*ρ j k → r*ρ j k'≤‖z-actualSideMark d c k'‖
  ρ_nest:∀j k,k<p (l*j+1)→∀z,‖z-actualSideMark d c k‖<r*ρ j k→
    Λ*‖χ j (k%p (l*j)) z‖≤1/r
  size:∀j i,i<p (l*j)→∃(x:ℂ)(s:ℝ),0<s∧
    (∀z,Λ*‖χ j i z‖<r → ‖z-x‖<R*s)∧s/R≤Metric.diam {z|Λ*‖χ j i z‖=1}∧
    (∀i'<p (l*(j+1)),i'%p (l*j)=i→s/R≤Metric.diam {z|‖χ (j+1) i' z‖=1})∧
    ∀k<p (l*j+1),k%p (l*j)=i→s/R≤ρ j k
  τ_pth:∀j k,k<p (l*(j+1)+1)→
    FullPath (actualSideChartChildPiece p l χ r Λ j (k%p (l*j)))
      ((χ j (k%p (l*j))).symm (1/(Λ:ℂ)))
      ((χ (j+1) (k%p (l*(j+1)))).symm 1) (τ j k)
  σ_pth:∀j k,k<p (l*j+1)→
    FullPath (actualSideChartLastPiece d c p l χ ρ r Λ j (k%p (l*j)))
      ((χ j (k%p (l*j))).symm (1/(Λ:ℂ)))
      (actualSideMark d c k+(ρ j k:ℂ)) (σ j k)
  τ_bdd:∀j i,i<p (l*j)→
    ActualSideBdd (actualSideChartChildPiece p l χ r Λ j i)
      ((χ j i).symm (1/(Λ:ℂ))) C {k|k<p (l*(j+1)+1)∧k%p (l*j)=i} (τ j)
  σ_bdd:∀j i,i<p (l*j)→
    ActualSideBdd (actualSideChartLastPiece d c p l χ ρ r Λ j i)
      ((χ j i).symm (1/(Λ:ℂ))) C {k|k<p (l*j+1)∧k%p (l*j)=i} (σ j)

/-- Full Side: true E has its literal dynamics; Eaux has
the actual B10 metric class witnesses. Both use the SAME
starts, endpoints, and finite postcritical prefixes. -/
structure ActualGeneralSide {d:ℕ}(hd:2≤d)(c:ℂ)(p:ℕ→ℕ)(l:ℕ)
    (r Λ R C δ:ℝ) extends ActualSideMetrics hd c p l r Λ R C δ where
  ω:ℕ→ℕ→ℝ→ℂ
  E:ℕ→ℕ→ℝ→ℂ
  Eaux:ℕ→ℕ→ℝ→ℂ
  w:ℕ→ℕ→ℕ→ℝ→ℂ
  ω_pth:∀j k,k<p (l*j+1)→
    FullPath ({z|1≤‖χ j (k%p (l*j)) z‖}∩(positivePostcritical d c)ᶜ)
      (actualSideStart hd c δ k) ((χ j (k%p (l*j))).symm 1) (ω j k)
  root_ω_outside:∀k<p (l*0+1),∀i<p 0,∀t∈I₁,1≤‖χ 0 i (ω 0 k t)‖
  E_step:∀j k,k+1<p (l*j+1)→E j (k+1)=criticalIter d c∘E j k
  E_pth:∀j k,k<p (l*j+1)→LandedPath (finitePostcritical d c (p (l*j+1)))ᶜ
      (actualSideStart hd c δ k) (actualSideMark d c k) (E j k)
  Eaux_pth:∀j k,k<p (l*j+1)→LandedPath (finitePostcritical d c (p (l*j+1)))ᶜ
      (actualSideStart hd c δ k) (actualSideMark d c k) (Eaux j k)
  step:∀j k,k<p (l*(j+1)+1)→
    Lnd (positivePostcritical d c)ᶜ (ω (j+1) k)
      (join (actualSideHigh hd c δ p l j k)
        (join (ω j (actualSideParent p l j k))
          (join (physicalChartRadial (χ j (k%p (l*j))) Λ) (τ j k))))
  loop:∀j k,k<p (l*j+1)→∀k',k'<p (l*j+1)→k%p (l*j)=k'%p (l*j)→
    Lnd (positivePostcritical d c)ᶜ (join (ω j k) (reversePath (ω j k'))) (w j k k')
  tail:∀j i,i<p (l*j)→Lnd (finitePostcritical d c (p (l*j)))ᶜ
    (join (ω j i) (fun t=>(χ j i).symm ((1-t:ℝ):ℂ))) (Eaux j i)
  last:∀j k,k<p (l*j+1)→Lnd (finitePostcritical d c (p (l*j+1)))ᶜ
    (join (ω j k)
      (join (physicalChartRadial (χ j (k%p (l*j))) Λ)
        (join (σ j k) (fun t=>actualSideMark d c k+(((1-t)*ρ j k:ℝ):ℂ))))) (Eaux j k)

/-- The SAME finite comparison F for both families and for
all full-prefix w classes. The shallow E and Eaux only need
their own-mark complement, as in actual ReB.Cmp. -/
def ActualGeneralCmp {d:ℕ}{hd:2≤d}{a b:ℂ}{p:ℕ→ℕ}{l:ℕ}{r Λ R C δ:ℝ}
    (S:ActualGeneralSide hd a p l r Λ R C δ)(T:ActualGeneralSide hd b p l r Λ R C δ):Prop:=
  ∀J:ℕ,∃F:ℂ≃ₜℂ,ActualSideQC F∧
    (∀t≥δ,∀A:ℝ,F (directPhysicalStrip hd a (t,A))=directPhysicalStrip hd b (t,A))∧
    (∀k<p (l*J+1),F (actualSideMark d a k)=actualSideMark d b k)∧
    ∀j≤J,∀k<p (l*j+1),
      Lnd (finitePostcritical d b (p (l*j+1)))ᶜ (F∘S.E j k) (T.E j k)∧
      Lnd (finitePostcritical d b (p (l*j+1)))ᶜ (F∘S.Eaux j k) (T.Eaux j k)∧
      ∀k'<p (l*j+1),k%p (l*j)=k'%p (l*j)→
        Lnd (finitePostcritical d b (p (l*J+1)))ᶜ (F∘S.w j k k') (T.w j k k')

end GeneralMultibrot.ActualNormalizedFilledEnd
