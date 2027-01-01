/- Actual H4 correction: a whole sewn one-hole ring can contain
other fine bushes, so it is NOT mapped globally into a multi-hole
canonical end. Map both the true global canonical cover and the
sewn one-hole ring to a common original physical one-hole ring.
There their cyclic fibers are genuine on the entire strip. Two
integer choices give the exact nested inclusion square. -/
module
public import GeneralMultibrot.ActualDLH4LocalInclusionAlignment
public import GeneralMultibrot.ActualDLH4TerminalSameLine

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalStripAutomorphism (convex_S)
open GeneralMultibrot.ActualJordanRingHeight
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1600000

/-- Two actual lift maps with the same physical projection
into the same one-hole strip differ by a single integer,
without a lower collar assumption. -/
theorem actual_H4_whole_ring_integer {U K:Set ℂ}(A:RingCoordinates U K)
    {h:ℝ}(hh:0<h){g j:ℂ → ℂ}
    (gc:ContinuousOn g (S h))(jc:ContinuousOn j (S h))
    (gm:MapsTo g (S h) (S A.h))(jm:MapsTo j (S h) (S A.h))
    (hP:∀z∈S h,A.P (g z)=A.P (j z)):
    ∃n:ℤ,∀z∈S h,j z=g z+n:=by
  let z₀:ℂ:=(h/2:ℝ)*I
  have hz₀:z₀∈S h:=by change 0<z₀.im ∧ z₀.im<h;simp [z₀,hh,half_lt_self hh]
  obtain ⟨n,hn⟩:=A.fibers _ (gm hz₀) _ (jm hz₀) (hP _ hz₀)
  refine ⟨n,A.chart.af.uniq (convex_S _).isPreconnected jc (gc.add continuousOn_const) jm ?_ hz₀ hn⟩
  intro z hz
  rw [A.chart.af.per (gm hz) n]
  exact (hP _ hz).symm

/-- Genuine old/coarse and new/fine physical one-hole target
rings. The source and target canonical lifts go to these
rings, as do the sewn actual local covers. The three actual
inclusion lift maps can be normalized to one common square.
No global projection of a sewn one-hole complement into a
multi-hole canonical domain is asserted. -/
theorem actual_H4_common_physical_ring_square {U K T V W B L:Set ℂ}
    (A:RingCoordinates U K)(D:RingCoordinates U T)
    (Ao:RingCoordinates V B)(Do:RingCoordinates W L)
    {P Q rho:ℂ → ℂ}{h k:ℝ}
    (E₀:EndTransport Q Ao.P id k Ao.h)(E₁:EndTransport P Do.P id h Do.h)
    (Es:EndTransport A.P Ao.P rho A.h Ao.h)(Et:EndTransport D.P Do.P rho D.h Do.h)
    {Jg J ℒ:ℂ → ℂ}
    (Jgd:DifferentiableOn ℂ Jg (S h))(Jgm:MapsTo Jg (S h) (S k))
    (Jge:∀z∈S h,Q (Jg z)=P z)
    (Jd:DifferentiableOn ℂ J (S D.h))(Jm:MapsTo J (S D.h) (S A.h))
    (Je:∀z∈S D.h,A.P (J z)=D.P z)(Jp:∀z∈S D.h,J (z+1)=J z+1)
    (ℒd:DifferentiableOn ℂ ℒ (S Do.h))(ℒm:MapsTo ℒ (S Do.h) (S Ao.h))
    (ℒe:∀z∈S Do.h,Ao.P (ℒ z)=Do.P z)(ℒp:∀z∈S Do.h,ℒ (z+1)=ℒ z+1)
    (hh:0<h):
    ∃J' ℒ':ℂ → ℂ,
      DifferentiableOn ℂ J' (S D.h) ∧ MapsTo J' (S D.h) (S A.h)∧
      (∀z∈S D.h,A.P (J' z)=D.P z)∧
      (∀z∈S D.h,J' (z+1)=J' z+1)∧
      DifferentiableOn ℂ ℒ' (S Do.h) ∧ MapsTo ℒ' (S Do.h) (S Ao.h)∧
      (∀z∈S Do.h,Ao.P (ℒ' z)=Do.P z)∧
      (∀z∈S Do.h,ℒ' (z+1)=ℒ' z+1)∧
      (∀z∈S h,E₀.T (Jg z)=ℒ' (E₁.T z))∧
      ∀z∈S D.h,Es.T (J' z)=ℒ' (Et.T z):=by
  obtain ⟨n,hn⟩:=actual_H4_whole_ring_integer Ao hh
    (ℒd.continuousOn.comp E₁.d.continuousOn E₁.m)
    (E₀.d.continuousOn.comp Jgd.continuousOn Jgm) (ℒm.comp E₁.m) (E₀.m.comp Jgm)
    (fun z hz=>by rw [Function.comp_apply,Function.comp_apply,ℒe _ (E₁.m hz),E₁.c _ hz,
      E₀.c _ (Jgm hz),Jge _ hz])
  let ℒ':ℂ → ℂ:=fun z=>ℒ z+n
  have ℒ'd:DifferentiableOn ℂ ℒ' (S Do.h):=ℒd.add_const _
  have ℒ'm:MapsTo ℒ' (S Do.h) (S Ao.h):=fun z hz=>add_mem (ℒm hz) n
  have ℒ'e:∀z∈S Do.h,Ao.P (ℒ' z)=Do.P z:=fun z hz=>(Ao.chart.af.per (ℒm hz) n).trans (ℒe _ hz)
  have ℒ'p:∀z∈S Do.h,ℒ' (z+1)=ℒ' z+1:=by intro z hz;dsimp [ℒ'];rw [ℒp _ hz];ring
  have hBig:∀z∈S h,E₀.T (Jg z)=ℒ' (E₁.T z):=fun z hz=>hn z hz
  obtain ⟨r,hr⟩:=actual_H4_whole_ring_integer Ao D.chart.af.h_pos
    (Es.d.continuousOn.comp Jd.continuousOn Jm)
    (ℒ'd.continuousOn.comp Et.d.continuousOn Et.m)
    (Es.m.comp Jm) (ℒ'm.comp Et.m)
    (fun z hz=>by rw [Function.comp_apply,Function.comp_apply,Es.c _ (Jm hz),Je _ hz,ℒ'e _ (Et.m hz),Et.c _ hz])
  let J':ℂ → ℂ:=fun z=>J z+r
  have J'm:MapsTo J' (S D.h) (S A.h):=fun z hz=>add_mem (Jm hz) r
  refine ⟨J',ℒ',Jd.add_const _,J'm,fun z hz=>(A.chart.af.per (Jm hz) r).trans (Je _ hz),?_,
    ℒ'd,ℒ'm,ℒ'e,ℒ'p,hBig,?_⟩
  · intro z hz;dsimp [J'];rw [Jp _ hz];ring
  · intro z hz
    change Es.T (J z+r)=ℒ' (Et.T z)
    rw [actual_H4_complex_deck_one Es.per _ (Jm hz)]
    exact (hr _ hz).symm

/-- The local source/old lift terminal is identified through
the common PHYSICAL one-hole target. This variant uses only
the literal projected path equality on the selected actual
middle, after the common square has been normalized. -/
theorem actual_H4_terminal_through_common_ring {U K T V B:Set ℂ}
    (hU:IsOpen U)(hK:IsCompact K)(A:RingCoordinates U K)(D:RingCoordinates U T)
    (Ao:RingCoordinates V B){rho:ℂ → ℂ}
    (E:EndTransport A.P Ao.P rho A.h Ao.h)
    {J:ℂ → ℂ}(Jd:DifferentiableOn ℂ J (S D.h))(Jm:MapsTo J (S D.h) (S A.h))
    (Je:∀z∈S D.h,A.P (J z)=D.P z)
    {p q:ℂ}(Γ:Path p q){γ:ℝ → ℂ}
    (γc:ContinuousOn γ (Ioo 0 1))(γm:MapsTo γ (Ioo 0 1) (S D.h))
    (hγ:∀t∈Ioo (0:ℝ) 1,D.P (γ t)=Γ.extend t)
    {w:ℂ}(hw:w∈S A.h)(hP:A.P w=p)
    (hLimit:Tendsto (E.T∘J∘γ) (𝓝[>] (0:ℝ)) (𝓝 (E.T w))):
    Tendsto (J∘γ) (𝓝[>] (0:ℝ)) (𝓝 w):=by
  let ξ:=J∘γ
  have ξm:MapsTo ξ (Ioo (0:ℝ) 1) (S A.h):=Jm.comp γm
  have hΓL:Tendsto Γ.extend (𝓝[>] (0:ℝ)) (𝓝 p):=by
    simpa using Γ.continuous_extend.continuousAt.tendsto.mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
  obtain ⟨v,hv,hPv,hvL⟩:=actual_AF_interior_start_limit (hU.sdiff hK.isClosed) A.chart.af
    Γ.continuous_extend.continuousOn (Jd.continuousOn.comp γc γm) ξm
    (fun t ht=>(Je _ (γm ht)).trans (hγ _ ht)) (hP ▸ A.chart.af.maps hw) hΓL
  have hEL:Tendsto (E.T∘ξ) (𝓝[>] (0:ℝ)) (𝓝 (E.T v)):=
    (E.d.continuousOn.continuousAt ((CanonicalQuadCore.isOpen_S _).mem_nhds hv)).tendsto.comp hvL
  have he:E.T v=E.T w:=tendsto_nhds_unique hEL hLimit
  obtain ⟨n,hn⟩:=A.fibers _ hw _ hv (hP.trans hPv.symm)
  rw [hn,actual_H4_complex_deck_one E.per _ hw] at he
  have hn₀:(n:ℂ)=0:=add_left_cancel (he.trans (add_zero _).symm)
  have hn₁:n=0:=by exact_mod_cast hn₀
  have hvw:v=w:=by simpa [hn₁] using hn
  exact hvw ▸ hvL

end GeneralMultibrot.ActualDLRealAttachment
