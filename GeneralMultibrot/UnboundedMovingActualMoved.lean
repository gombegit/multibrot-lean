/- Actual large-k scale transport (Jaswal Lemma 7.2), with genuine
physical inverse lifts and the proved relative displacement. The
ordinary universal-lift QI and ring modulus remain explicit inputs. -/
module
public import GeneralMultibrot.UnboundedMovingActualStep
public import GeneralMultibrot.UnboundedMovingCircles
@[expose] public section
noncomputable section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.UnboundedMovingActualStep GeneralMultibrot.UnboundedMovingActualConf
open GeneralMultibrot.UnboundedMovingCircles GeneralMultibrot.UnboundedMotionLiftCompare
open GeneralMultibrot.UnboundedMotionDisplaceAux GeneralMultibrot.UnboundedMotionRelativeQI
open GeneralMultibrot.UnboundedDiskMetric GeneralMultibrot.Slod
namespace GeneralMultibrot.UnboundedMovingActualMoved
set_option maxHeartbeats 3500000

def ScaleAt (d k nm:ℕ)(c:ℂ)(W:Set ℂ)(a:ℤ→ℂ)(A:ℝ):Prop:=
  ∀P:ℤ→ℂ→ℂ,(∀i,P (i+nm)=P i) → (∀i,Based Wᶜ (a i) (P i)) →
    (∀i,InjOn (P i) (ball 0 (1-A/k)))∧
    (∀i j:ℤ,¬(nm:ℤ)∣j-i → Disjoint (P i '' ball 0 (1-A/k)) (P j '' ball 0 (1-A/k)))∧
    (∀i,∀u∈ball (0:ℂ) (1-A/k),∀ (l:ℕ), 1 ≤ l → l≤k*nm → P i u≠criticalOrbit d c l)∧
    Conf.Near d k nm c P (A/k)

structure Moved (C C₁ C₂ ε b R:ℝ)(nm:ℕ)(s:ℂ)(P Q:ℤ→ℂ→ℂ)(M:Motion)(h g:ℤ→ℂ→ℂ):Prop where
  lift:∀i,Lift (P i) (Q i) (M.H s) (h i)
  circ:Circles C C₁ ε b nm h g
  g0:∀i,g i 0=0
  b_pos:0<b
  b_le:b≤1/2
  εb:4*ε≤b
  R_pos:1/2≤R
  R_lt:R<1
  bR:b≤C₂*(1-R)
  Rb:1-R≤C₂*b
  out:∀i u,‖u‖=1-b → R≤‖h i u‖∧1-R≤C₂*(1-‖h i u‖)
  ins:∀i v,‖v‖<R → ‖g i v‖<1-b

lemma periodic_congr {α:Type*}{P:ℤ→α}{nm:ℕ}(h:∀i,P (i+nm)=P i){i j:ℤ}(he:(nm:ℤ)∣j-i):P j=P i:=by
  obtain ⟨m,hm⟩:=he
  have key:∀(m i:ℤ),P (i+m*nm)=P i:=by
    intro m
    induction m using Int.induction_on with
    |zero=>simp
    |succ m ih=>intro i;rw [←ih i,←h (i+m*nm)];ring_nf
    |pred m ih=>intro i;rw [←ih i,←h (i+(-(m:ℤ)-1)*nm)];ring_nf
  rw [show j=i+m*nm by rw [mul_comm];omega,key]

theorem actual_exists_moved {C Cξ:ℝ}(hC:1≤C)(hCξ:1≤Cξ)(hQ:ActualMotionQI C)
    (hMod:ActualMotionModulus):
    ∃ Q₀ C' C₂:ℝ,2≤Q₀∧32≤C'∧2*Q₀≤C'∧1≤C₂∧
      ∀(ι:Type)(d k nm:ℕ)(c:ℂ→ℂ)(w:ι→ℂ→ℂ)(a:ℤ→ℂ→ℂ)(W:Finset ℂ)(s:ℂ)
        (P Q:ℤ→ℂ→ℂ)(ε:ℝ)(M:Motion),
        Step d k nm c w a W s P Q ε M →
        ∀(A L:ℝ)(ζ:ℂ),1≤A → ε=A/k → Real.log (10*k)≤L →
          IsPrimitiveRoot ζ k → (∀i,‖(deriv (criticalIter d (c 0))^[nm] (a i 0))⁻¹-ζ‖≤Cξ/k^2) →
          Conf.Near d k nm (c 0) P ε → C'*(L*A)≤k →
          ∃ h g R,Moved C (relativeBound hC) C₂ ε (Q₀*L*A/k) R nm s P Q M h g:=by
  obtain ⟨c₀,K₀,hc₀,hK₀,hnet⟩:=Conf.net hCξ
  obtain ⟨C₂,b₀,hC₂,hb₀,hb₀2,hcirc⟩:=circles hC (relativeBound_nonneg hC)
  set Q₀:=K₀+4 with hQ₀
  set C':=32+1/c₀+Q₀/b₀ with hC'
  have hQb:0<Q₀/b₀:=by positivity
  have hQb2:2*Q₀≤Q₀/b₀:=by rw [le_div_iff₀ hb₀];nlinarith
  have hcp:0<1/c₀:=by positivity
  refine ⟨Q₀,C',C₂,by linarith,by linarith,by linarith,hC₂,?_⟩
  intro ι d k nm c w a W s P Q ε M D A L ζ hA hεA hL hζ hm hnear hk
  have hs:=D.s_mem
  have hε0:=D.cf.ε_pos
  have hε1:=D.cf.ε_le
  have hk0:(0:ℝ)<k:=by exact_mod_cast (by have :=D.cf.two_le;omega:0<k)
  have hL1:1≤L:=by
    refine le_trans ?_ hL
    rw [Real.le_log_iff_exp_le (by positivity)]
    have : (2:ℝ)≤k:=by exact_mod_cast D.cf.two_le
    linarith [Real.exp_one_lt_d9]
  have hεL:ε*L=L*A/k:=by rw [hεA];ring
  have hεLC:C'*(ε*L)≤1:=by rw [hεL,←mul_div_assoc,div_le_one hk0];exact hk
  have hεL0:0<ε*L:=by positivity
  have hεε:ε≤ε*L:=le_mul_of_one_le_right hε0.le hL1
  set b:=Q₀*L*A/k with hb
  have hbε:b=Q₀*(ε*L):=by rw [hεL,hb];ring
  have hb0:0<b:=by rw [hbε];positivity
  have hbb:b≤b₀:=by
    have h2:Q₀/b₀*(ε*L)≤1:=by nlinarith
    rw [div_mul_eq_mul_div,div_le_one hb₀] at h2
    rw [hbε];exact h2
  have hcc:ε*L≤c₀:=by
    have h2:1/c₀*(ε*L)≤1:=by nlinarith
    rw [div_mul_eq_mul_div,one_mul,div_le_one hc₀] at h2
    exact h2
  have h2ε:4*ε≤b:=by rw [hbε];nlinarith
  have hex:∀i:ℤ,∃h g,Lift (P i) (Q i) (M.H s) h ∧ ContinuousOn g (ball 0 1)∧
      (∀u∈ball (0:ℂ) 1,g u∈ball (0:ℂ) 1)∧g 0=0∧
      (∀u∈ball (0:ℂ) 1,g (h u)=u)∧∀u∈ball (0:ℂ) 1,h (g u)=u:=by
    intro i
    obtain ⟨h,hh⟩:=actual_based_motion_lift (D.cf.based i) (D.based' i) D.terminalOpen
      (fun z hz=>(D.complement_iff z).2 hz) (D.aM i s hs)
    obtain ⟨g,hg,h2,h3⟩:=hh.inverse (D.cf.based i) (D.based' i) D.cf.W_open D.complement_iff (D.aM i s hs)
    exact ⟨h,g,hh,hg.cont,hg.maps,hg.zero,h2,h3⟩
  choose h g hh hgc hgm hg0 hgh hhg using hex
  have hTransfer:=D.transfer hC hQ h g hh hgc hgm hgh hhg hg0
  have TT:Circles C (relativeBound hC) ε b nm h g:=by
    refine ⟨D.cf.nm_pos,fun i=>(hh i).cont,fun i=>(hh i).maps,hgc,hgm,hhg,hgh,fun i=>(hh i).zero,
      ?_,?_,?_,?_⟩
    · intro i i' hii
      have h2:=hh i'
      rw [D.cf.π_congr hii,periodic_congr D.per' hii] at h2
      exact (D.based' i).lift_uniq ((convex_ball (0:ℂ) 1).isPreconnected) (hh i).cont h2.cont (hh i).maps
        (fun u hu=>(hh i).eq u hu |>.trans (h2.eq u hu).symm) zero_D (by rw [(hh i).zero,h2.zero])
    · intro i u hu v hv
      simpa only [dD_eq_dd] using hQ M W s _ _ (P i) (Q i) (h i) D.hs (D.cf.based i) (D.based' i) (hh i) u hu v hv
    · intro i
      exact hMod M W s _ _ (P i) (Q i) (h i) D.hs (D.cf.based i) (D.based' i) (hh i)
    · intro i i' u z hu hz
      obtain ⟨j,hj,hji,hjI⟩:=hnet d k nm (c 0) _ _ P ε A L ζ D.cf hA hεA hL hζ hm hnear hcc b
        (by rw [hbε];nlinarith) (hbb.trans hb₀2) i i' u z hu hz
      obtain ⟨I,hI⟩:=D.cf.exists_inv i hj.le
      obtain ⟨I',a1,a2,a3,a4,a5,a6⟩:=hTransfer i hj.le hI
      exact ⟨i-j,I,I',hji,hjI I hI,hI.diff,hI.maps,a1,a2,a3,a5,a6⟩
  obtain ⟨R,hR1,hR2,hR3,hR4,hR5,hR6⟩:=hcirc ε b nm h g TT hε0 (by linarith) hbb
  exact ⟨h,g,R,hh,TT,hg0,hb0,hbb.trans hb₀2,h2ε,hR1,hR2,hR3,hR4,hR5,hR6⟩

/-- The whole moved scale is preserved, including all true critical
prefix marks and the full-return inverse condition. -/
theorem actual_partB {C C₂ ε b R:ℝ}(hC:1≤C)(hQ:ActualMotionQI C)(hC₂:1≤C₂)
    {ι:Type*}{d k nm:ℕ}{c:ℂ→ℂ}{w:ι→ℂ→ℂ}{a:ℤ→ℂ→ℂ}{W:Finset ℂ}{s:ℂ}
    {P Q:ℤ→ℂ→ℂ}{M:Motion}{h g:ℤ→ℂ→ℂ}(D:Step d k nm c w a W s P Q ε M)
    (T:Moved C (relativeBound hC) C₂ ε b R nm s P Q M h g)(hnear:Conf.Near d k nm (c 0) P ε)
    (hinj:∀i,InjOn (P i) (ball 0 (1-ε)))
    (hdisj:∀i j:ℤ,¬(nm:ℤ)∣j-i → Disjoint (P i '' ball 0 (1-ε)) (P j '' ball 0 (1-ε)))
    {x₁:ℝ}(hA₁:(4+8*Real.exp (relativeBound hC+C*2))*C₂*b≤x₁):
    (∀i,InjOn (Q i) (ball 0 (1-x₁)))∧
    (∀i j:ℤ,¬(nm:ℤ)∣j-i → Disjoint (Q i '' ball 0 (1-x₁)) (Q j '' ball 0 (1-x₁)))∧
    (∀i,∀u∈ball (0:ℂ) (1-x₁),∀ (l:ℕ),1≤l → l≤k*nm → Q i u≠criticalOrbit d (c s) l)∧
    Conf.Near d k nm (c s) Q x₁ := by
  have hs := D.s_mem
  have hR2 := T.R_lt
  have hb0' := T.b_pos
  have hεb := T.εb
  have hble := T.b_le
  have hε0 := D.cf.ε_pos
  have hK₁1 : C₂ ≤ (4 + 8 * Real.exp (relativeBound hC + C * 2)) * C₂ := by nlinarith [Real.exp_pos (relativeBound hC + C * 2)]
  have hρ : 1 - x₁ ≤ R := by nlinarith [T.Rb, T.b_pos]
  have hin : ∀ i, ∀ v ∈ ball (0 : ℂ) (1 - x₁), ‖v‖ < R ∧ v ∈ ball (0 : ℂ) 1 ∧ g i v ∈ ball (0 : ℂ) (1 - ε) := fun i v hv => by
    have h2 : ‖v‖ < R := (mem_ball_zero_iff.1 hv).trans_le hρ
    exact ⟨h2, by rw [mem_ball_zero_iff]; linarith, by rw [mem_ball_zero_iff]; linarith [T.ins i v h2]⟩
  have hQeq : ∀ i, ∀ v ∈ ball (0 : ℂ) (1 - x₁), Q i v = M.H s (P i (g i v)) := fun i v hv => by
    have h2 := (hin i v hv).2.1
    rw [← (T.lift i).eq _ (T.circ.gmaps i v h2), T.circ.hg i v h2]
  refine ⟨fun i x hx y hy hxy => ?_, fun i j hij => ?_, fun i u hu l hl hln => ?_, fun i => ?_⟩
  · rw [hQeq i x hx, hQeq i y hy] at hxy
    have h2 := hinj i (hin i x hx).2.2 (hin i y hy).2.2 ((M.H s).injective hxy)
    rw [← T.circ.hg i x (hin i x hx).2.1, h2, T.circ.hg i y (hin i y hy).2.1]
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    rw [hQeq i x hx, hQeq j y hy] at hxy
    have h2 := (M.H s).injective hxy
    exact Set.disjoint_left.1 (hdisj i j hij) ⟨_, (hin i x hx).2.2, rfl⟩ ⟨_, (hin j y hy).2.2, h2⟩
  · rw [hQeq i u hu]; exact D.avoid s hs i _ (hin i u hu).2.2 l hl hln
  · obtain ⟨I, hI, hIn⟩ := hnear i
    have hii : (nm : ℤ) ∣ i - (k * nm : ℕ) - i := ⟨-k, by push_cast; ring⟩
    have e1 : P (i - (k * nm : ℕ)) = P i := D.cf.π_congr hii
    have e2 : Q (i - (k * nm : ℕ)) = Q i := periodic_congr D.per' hii
    obtain ⟨I', a1, a2, a3, a4, a5, -⟩ := D.transfer hC hQ h g T.lift T.circ.gcont T.circ.gmaps T.circ.gh T.circ.hg T.g0 i (j := k * nm) le_rfl (I := I) (by rw [e1]; exact hI)
    rw [e2] at a4
    have hsub : ball (0 : ℂ) (1 - x₁) ⊆ {v ∈ ball (0 : ℂ) 1 | g i v ∈ ball (0 : ℂ) (1 - ε)} := fun v hv => (hin i v hv).2
    refine ⟨I', ⟨a1.mono hsub, a2.mono_left hsub, a3, fun v hv => a4 v (hsub hv)⟩, fun v hv => ?_⟩
    refine le_trans ?_ hA₁
    have a5' : ∀ x ∈ ball (0 : ℂ) (1 - ε), dD (I' (h i x)) (h i (I x)) ≤ relativeBound hC := fun x hx => by
      have h2 := a5 x hx
      rwa [T.circ.per i _ hii (hI.maps hx)]
    refine T.circ.near_id (by linarith) D.cf.ε_pos (by linarith) T.b_le (fun u hu => (T.out i u hu).1) T.Rb (T.ins i) (I := I) (fun x hx => ?_)
      a1 a2 a5' (hin i v hv).1 (mem_D.1 (hin i v hv).2.1)
    have hxε : x ∈ ball (0 : ℂ) (1 - ε) := by rw [mem_ball_zero_iff, hx]; linarith
    refine ⟨hI.maps hxε, dD_of_near (mem_D.1 (hI.maps hxε)) (by rw [hx]; linarith) le_rfl ?_⟩
    rw [hx]
    refine (hIn x hxε).trans ?_
    linarith


end GeneralMultibrot.UnboundedMovingActualMoved
