using W=__uint128_t;
bool signs(U set){
 W pivot[128]={},edge[20][20]={};
 int v[20],n=0,k=0;
 LOOP(i,set)v[n++]=i;
 for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(adj[v[i]]>>v[j]&1){
 if(k>125)return true;edge[i][j]=W(1)<<++k;edge[j][i]=edge[i][j]|1;
 }
 for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(edge[i][j]){
 for(int c=0;c<n;c++)if(edge[c][i]&&edge[c][j])
 for(int d=0;d<c;d++)if(!edge[c][d]&&edge[d][i]&&edge[d][j]){
 W row=edge[c][i]^edge[c][j]^edge[d][i]^edge[d][j];
 while(row>1){int b=row>>64?127-__builtin_clzll(row>>64):63-__builtin_clzll(row);
 if(!pivot[b]){pivot[b]=row;break;}row^=pivot[b];}
 if(row==1)return false;
 }}
 return true;
}
