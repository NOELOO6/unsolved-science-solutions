ReadModules := function(bound, mult)
    local n, p, field, mats, g, i, module, fac, d, A, B, row, x;
    n := Length(mult);
    for p in Set(FactorsInt(bound)) do
        field := GF(p);
        mats := [];
        for g in [1..n] do
            A := NullMat(n,n,field);
            for i in [1..n] do
                A[i][mult[i][g]] := One(field);
            od;
            Add(mats,A);
        od;
        module := GModuleByMats(mats,field);
        for fac in MTX.CompositionFactors(module) do
            d := MTX.Dimension(fac);
            if p^d <= bound then
                Print("MODULE ",p," ",d,"\n");
                for B in MTX.Generators(fac) do
                    for row in B do
                        for x in row do
                            Print(IntFFE(x),"\n");
                        od;
                    od;
                od;
                Print("ENDMODULE\n");
            fi;
        od;
    od;
    Print("FINISHED\n");
end;;
