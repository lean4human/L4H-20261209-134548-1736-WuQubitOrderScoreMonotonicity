# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is Wu’s qubit Jensen–Shannon order score strictly increasing?

## Original statement

    For \(0\le t\le 1/2\), let \(\theta\in[0,\pi/2]\) satisfy \(t=\sin(\theta)/2\). Consider the binary sharp measurements on \(\mathbb C^2\) given by \(A=\sigma_z\) and \(B=\cos(\theta)\sigma_z+\sin(\theta)\sigma_x\), with spectral projectors \(P_a=(I+aA)/2\) and \(Q_b=(I+bB)/2\) for \(a,b\in\{-1,1\}\).
    
    For a qubit density matrix \(\rho\), the two Lüders records on the same outcome pairs \((a,b)\) are
    \[
    p^\rho_{AB}(a,b)=\operatorname{Tr}(\rho P_aQ_bP_a),\qquad
    p^\rho_{BA}(a,b)=\operatorname{Tr}(\rho Q_bP_aQ_b).
    \]
    With Shannon entropy \(H\) in bits, write \(D_{\mathrm{JS}}(p,q)=H((p+q)/2)-(H(p)+H(q))/2\) and define
    \[
    \Psi(t)=\max_{\rho\succeq 0,\ \operatorname{Tr}\rho=1}D_{\mathrm{JS}}(p^\rho_{AB},p^\rho_{BA}).
    \]
    Is \(\Psi(t_1)<\Psi(t_2)\) for every \(0\le t_1<t_2\le 1/2\)?

## Source or original work

    Shengjun Wu, Measurement-order dependence bounds uncertainty, contextuality, steering, and Bell nonlocality, arXiv:2611.24604v1 (2026). §II.C after Theorem 1 (printed p. 4) and §VIII (printed p. 15).

## Definitions and assumptions

    The maximum ranges over all positive semidefinite complex \(2\times2\) matrices of trace one. For each comparison of the two orders the input state is shared, and the labels \(a,b\) always refer to measurements \(A,B\), respectively. A zero probability contributes \(0\) to entropy. Relabeling the outcomes of one measurement permits the acute-angle convention, including both endpoints.
    
    The Lean file uses the equivalent bisector coordinates. For \(s=(1-\sqrt{1-4t^2})/2\), the two Bloch axes are \((\sqrt{s},0,\sqrt{1-s})\) and \((-\sqrt{s},0,\sqrt{1-s})\). Their angle has cosine \(1-2s\) and sine \(2\sqrt{s(1-s)}=2t\). A common unitary preserves the joint record values under transport of the density matrix. The supremum in Lean equals the attained maximum on the stated interval.
